#!/usr/bin/env python3
"""Gate 7b: Reject tautological, assertion-less, or silently skipping tests."""

from __future__ import annotations

import argparse
import ast
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from test_integrity_lean import check_golden_vectors, check_lean_tests_and_proofs  # noqa: E402
from test_integrity_py_checks import (  # noqa: E402
    check_py_parity_issues,
    is_complementary_boolop,
    is_vacuous_binary_assert,
    is_vacuous_compare,
)

ROOT = SCRIPTS_DIR.parent

SKIP_DECORATOR_NAMES = frozenset({"skip", "skipIf", "skipUnless", "expectedFailure"})
SKIP_CALL_NAMES = frozenset({"skipTest", "skip", "skipIf", "skipUnless"})
BANNED_EXCEPT_NAMES = frozenset({"AssertionError", "BaseException", "Exception"})
UNARY_BOOL_ASSERTS = frozenset({"assertTrue", "assertFalse"})
BINARY_CMP_ASSERTS = frozenset(
    {
        "assertEqual",
        "assertNotEqual",
        "assertIs",
        "assertIsNot",
        "assertLess",
        "assertLessEqual",
        "assertGreater",
        "assertGreaterEqual",
        "assertIn",
        "assertNotIn",
        "assertCountEqual",
    }
)
BINARY_KW_PAIRS: tuple[tuple[str, str], ...] = (
    ("first", "second"),
    ("a", "b"),
    ("member", "container"),
    ("expr1", "expr2"),
)


def _is_pure_const(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp):
        return _is_pure_const(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_pure_const(node.left) and _is_pure_const(node.right)
    if isinstance(node, ast.BoolOp):
        return all(_is_pure_const(v) for v in node.values)
    if isinstance(node, ast.Compare):
        return _is_pure_const(node.left) and all(_is_pure_const(c) for c in node.comparators)
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return all(_is_pure_const(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all(
            (k is None or _is_pure_const(k)) and _is_pure_const(v)
            for k, v in zip(node.keys, node.values)
        )
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id in {"len", "str", "int", "bool", "set", "list", "tuple", "frozenset"}
        and not node.keywords
    ):
        return all(_is_pure_const(a) for a in node.args)
    return False


def _is_self_compare(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Compare)
        and len(node.comparators) == 1
        and ast.dump(node.left) == ast.dump(node.comparators[0])
    )


def _call_name(call: ast.Call) -> str:
    if isinstance(call.func, ast.Attribute):
        return call.func.attr
    if isinstance(call.func, ast.Name):
        return call.func.id
    return ""


def _decorator_name(dec: ast.AST) -> str:
    target = dec.func if isinstance(dec, ast.Call) else dec
    if isinstance(target, ast.Attribute):
        return target.attr
    if isinstance(target, ast.Name):
        return target.id
    return ""


def _walk_without_nested_defs(node: ast.AST) -> list[ast.AST]:
    result: list[ast.AST] = []
    stack = list(ast.iter_child_nodes(node))
    while stack:
        cur = stack.pop()
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        result.append(cur)
        stack.extend(ast.iter_child_nodes(cur))
    return result


def _direct_assert_and_calls(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    local_methods: set[str],
) -> tuple[bool, set[str]]:
    has_assert = False
    calls: set[str] = set()
    for node in _walk_without_nested_defs(fn):
        if isinstance(node, ast.Assert):
            has_assert = True
        elif isinstance(node, ast.Call):
            name = _call_name(node)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "self":
                    if name in local_methods:
                        calls.add(name)
                    elif name.startswith("assert") or name == "fail":
                        has_assert = True
                elif name.startswith("assert") or name == "fail":
                    has_assert = True
            elif isinstance(node.func, ast.Name):
                if name in local_methods:
                    calls.add(name)
                elif name.startswith("assert") or name == "fail":
                    has_assert = True
    return has_assert, calls


def _has_reachable_assert(
    start: str,
    direct: dict[str, bool],
    edges: dict[str, set[str]],
) -> bool:
    seen: set[str] = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        if direct.get(cur, False):
            return True
        for nxt in edges.get(cur, ()):
            if nxt in direct and nxt not in seen:
                stack.append(nxt)
    return False


def _unary_arg(call: ast.Call) -> ast.AST | None:
    if call.args:
        return call.args[0]
    for kw in call.keywords:
        if kw.arg == "expr":
            return kw.value
    return None


def _binary_args(call: ast.Call) -> tuple[ast.AST, ast.AST] | None:
    if len(call.args) >= 2:
        return call.args[0], call.args[1]
    kw_map = {kw.arg: kw.value for kw in call.keywords if kw.arg}
    for k1, k2 in BINARY_KW_PAIRS:
        left = call.args[0] if len(call.args) == 1 else kw_map.get(k1)
        right = kw_map.get(k2)
        if left is not None and right is not None:
            return left, right
    return None


def _check_py_assertions(tree: ast.AST, rel: str, errors: list[str]) -> None:
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for dec in node.decorator_list:
                dname = _decorator_name(dec)
                if dname in SKIP_DECORATOR_NAMES:
                    errors.append(
                        f"{rel}:{dec.lineno}: banned skip decorator '@{dname}' on '{node.name}'"
                    )
        if isinstance(node, ast.Raise) and node.exc is not None:
            exc = node.exc
            exc_name = _call_name(exc) if isinstance(exc, ast.Call) else (
                exc.attr if isinstance(exc, ast.Attribute) else (exc.id if isinstance(exc, ast.Name) else "")
            )
            if exc_name == "SkipTest":
                errors.append(f"{rel}:{node.lineno}: banned silent skip 'raise SkipTest'")
        elif isinstance(node, ast.ExceptHandler):
            if node.type is None:
                errors.append(f"{rel}:{node.lineno}: bare 'except:' in test can swallow assertion failures")
            else:
                etypes = node.type.elts if isinstance(node.type, ast.Tuple) else [node.type]
                for et in etypes:
                    ename = et.attr if isinstance(et, ast.Attribute) else (et.id if isinstance(et, ast.Name) else "")
                    if ename in BANNED_EXCEPT_NAMES:
                        errors.append(
                            f"{rel}:{node.lineno}: catching '{ename}' in test can mask assertion failures"
                        )
        elif isinstance(node, ast.Assert):
            vac = is_vacuous_compare(node.test)
            if _is_pure_const(node.test):
                errors.append(f"{rel}:{node.lineno}: tautological constant assert statement")
            elif _is_self_compare(node.test):
                errors.append(f"{rel}:{node.lineno}: tautological self-comparison assert")
            elif vac is not None:
                errors.append(f"{rel}:{node.lineno}: tautological {vac} in assert")
            elif is_complementary_boolop(node.test, ast.Or):
                errors.append(f"{rel}:{node.lineno}: tautological complementary 'or' assert")
        elif isinstance(node, ast.Call):
            name = _call_name(node)
            if name == "skipTest" or (name in SKIP_CALL_NAMES and (isinstance(node.func, ast.Name) or isinstance(node.func, ast.Attribute))):
                errors.append(f"{rel}:{node.lineno}: banned silent skip call '{name}(...)'")
            elif name in UNARY_BOOL_ASSERTS:
                arg = _unary_arg(node)
                expect_truthy = name == "assertTrue"
                vac = is_vacuous_compare(arg, expect_truthy=expect_truthy) if arg is not None else None
                comp_op = ast.Or if expect_truthy else ast.And
                if arg is not None and _is_pure_const(arg):
                    errors.append(f"{rel}:{node.lineno}: tautological constant '{name}(...)'")
                elif arg is not None and _is_self_compare(arg):
                    errors.append(f"{rel}:{node.lineno}: tautological self-comparison '{name}(x == x)'")
                elif vac is not None:
                    errors.append(f"{rel}:{node.lineno}: tautological {vac} in '{name}(...)'")
                elif arg is not None and is_complementary_boolop(arg, comp_op):
                    errors.append(f"{rel}:{node.lineno}: tautological complementary boolean op in '{name}(...)'")
            elif name in BINARY_CMP_ASSERTS:
                pair = _binary_args(node)
                if pair is not None:
                    left, right = pair
                    vac_bin = is_vacuous_binary_assert(name, left, right)
                    if ast.dump(left) == ast.dump(right):
                        errors.append(
                            f"{rel}:{node.lineno}: tautological self-comparison '{name}(x, x)'"
                        )
                    elif _is_pure_const(left) and _is_pure_const(right):
                        errors.append(
                            f"{rel}:{node.lineno}: tautological constant comparison '{name}(const, const)'"
                        )
                    elif vac_bin is not None:
                        errors.append(f"{rel}:{node.lineno}: {vac_bin}")


def check_python_tests(root: Path) -> tuple[list[str], int]:
    errors: list[str] = []
    tests_dir = root / "scripts" / "tests"
    if not tests_dir.is_dir():
        return errors, 0
    files = sorted(tests_dir.glob("test_*.py"))
    for path in files:
        rel = path.relative_to(root).as_posix()
        try:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
        except (OSError, UnicodeDecodeError) as exc:
            errors.append(f"{rel}: failed to read file: {exc}")
            continue
        except SyntaxError as exc:
            errors.append(f"{rel}:{exc.lineno}: Python syntax error: {exc.msg}")
            continue
        _check_py_assertions(tree, rel, errors)

        mod_fn_map: dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = {
            item.name: item for item in tree.body if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef))
        }
        mod_funcs = set(mod_fn_map)
        mod_direct: dict[str, bool] = {}
        mod_edges: dict[str, set[str]] = {}
        for name, item in mod_fn_map.items():
            mod_direct[name], mod_edges[name] = _direct_assert_and_calls(item, mod_funcs)
        asserting_mod = {n for n in mod_direct if _has_reachable_assert(n, mod_direct, mod_edges)}
        test_groups: list[tuple[dict[str, ast.FunctionDef | ast.AsyncFunctionDef], list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]]]] = []
        mod_tests: list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]] = []
        for item in tree.body:
            if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and item.name.startswith("test_"):
                if item.name not in asserting_mod:
                    errors.append(f"{rel}:{item.lineno}: test '{item.name}' has no assertions")
                else:
                    mod_tests.append((item.name, item))
            elif isinstance(item, ast.ClassDef):
                cls_fn_map = dict(mod_fn_map)
                test_methods: list[ast.FunctionDef | ast.AsyncFunctionDef] = []
                for member in item.body:
                    if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        cls_fn_map[member.name] = member
                        if member.name.startswith("test_"):
                            test_methods.append(member)
                cls_funcs = set(cls_fn_map)
                cls_direct = dict(mod_direct)
                cls_edges = {k: set(v) for k, v in mod_edges.items()}
                for member in item.body:
                    if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        cls_direct[member.name], cls_edges[member.name] = _direct_assert_and_calls(
                            member, cls_funcs
                        )
                asserting_cls = {n for n in cls_direct if _has_reachable_assert(n, cls_direct, cls_edges)}
                cls_tests: list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]] = []
                for tm in test_methods:
                    if tm.name not in asserting_cls:
                        errors.append(
                            f"{rel}:{tm.lineno}: test '{item.name}.{tm.name}' has no assertions"
                        )
                    else:
                        cls_tests.append((f"{item.name}.{tm.name}", tm))
                if cls_tests:
                    test_groups.append((cls_fn_map, cls_tests))
        if mod_tests:
            test_groups.append((mod_fn_map, mod_tests))
        check_py_parity_issues(tree, rel, test_groups, errors)
    return errors, len(files)


def check_repo(root: Path) -> tuple[list[str], dict[str, int]]:
    py_errs, n_py = check_python_tests(root)
    lean_errs, n_lean = check_lean_tests_and_proofs(root)
    json_errs, n_vec = check_golden_vectors(root)
    return py_errs + lean_errs + json_errs, {
        "python_test_files": n_py,
        "lean_test_and_proof_files": n_lean,
        "golden_checks": n_vec,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args(argv)
    errors, stats = check_repo(args.root.resolve())
    if errors:
        print(f"check_test_integrity: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            "Fix: remove silent skipTest/@skip calls, tautological constant/self assertions, "
            "assertion-less test_* functions, trivial Lean True proofs, or empty golden expectations, "
            "then re-run python3 scripts/check_test_integrity.py."
        )
        return 1
    print(
        f"check_test_integrity: PASS ({stats['python_test_files']} Python test files, "
        f"{stats['lean_test_and_proof_files']} Lean test/proof files, "
        f"{stats['golden_checks']} golden checks — zero skips or tautologies)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
