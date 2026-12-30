#!/usr/bin/env python3
"""Control-flow and structural Python AST parity checks for Gate 7b."""

from __future__ import annotations

import ast

from test_integrity_py_exprs import (
    is_complementary_boolop,
    is_nonempty_literal_iter,
    is_vacuous_binary_assert,
    is_vacuous_compare,
    update_nonempty,
)

__all__ = [
    "check_py_parity_issues",
    "is_complementary_boolop",
    "is_vacuous_binary_assert",
    "is_vacuous_compare",
]

_MOCK_ASSERT_ATTRS = frozenset(
    {
        "assert_called",
        "assert_called_once",
        "assert_called_with",
        "assert_called_once_with",
        "assert_any_call",
        "assert_has_calls",
        "assert_not_called",
        "assert_awaited",
        "assert_awaited_once",
        "assert_awaited_with",
        "assert_awaited_once_with",
        "assert_any_await",
        "assert_has_awaits",
        "assert_not_awaited",
    }
)
_TRY_TYPES = (ast.Try, ast.TryStar) if hasattr(ast, "TryStar") else (ast.Try,)


def _contains_early_exit(node: ast.AST) -> bool:
    stack = list(ast.iter_child_nodes(node))
    while stack:
        cur = stack.pop()
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        if isinstance(cur, (ast.Return, ast.Break, ast.Continue)):
            return True
        stack.extend(ast.iter_child_nodes(cur))
    return False


def _is_direct_assert_call(call: ast.Call, asserting_funcs: set[str], local_funcs: set[str]) -> bool:
    fn = call.func
    name = fn.attr if isinstance(fn, ast.Attribute) else (fn.id if isinstance(fn, ast.Name) else "")
    if name in asserting_funcs:
        return True
    if name in local_funcs:
        return False
    return name.startswith("assert") or name == "fail"


def _stmt_is_unconditional_assert(
    stmt: ast.stmt,
    asserting_funcs: set[str],
    local_funcs: set[str],
    nonempty_names: set[str],
) -> bool:
    if isinstance(stmt, ast.Assert):
        return True
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
        return _is_direct_assert_call(stmt.value, asserting_funcs, local_funcs)
    if isinstance(stmt, (ast.With, ast.AsyncWith)):
        for item in stmt.items:
            if isinstance(item.context_expr, ast.Call) and _is_direct_assert_call(
                item.context_expr, asserting_funcs, local_funcs
            ):
                return True
        return _block_has_unconditional_assert(stmt.body, asserting_funcs, local_funcs, nonempty_names)
    if isinstance(stmt, _TRY_TYPES):
        if _block_has_unconditional_assert(stmt.finalbody, asserting_funcs, local_funcs, nonempty_names):
            return True
        if not stmt.handlers:
            return _block_has_unconditional_assert(stmt.body, asserting_funcs, local_funcs, nonempty_names)
        main_ok = _block_has_unconditional_assert(
            stmt.body, asserting_funcs, local_funcs, nonempty_names
        ) or _block_has_unconditional_assert(stmt.orelse, asserting_funcs, local_funcs, nonempty_names)
        return main_ok and all(
            _block_has_unconditional_assert(h.body, asserting_funcs, local_funcs, nonempty_names)
            for h in stmt.handlers
        )
    if isinstance(stmt, ast.If):
        return (
            bool(stmt.orelse)
            and _block_has_unconditional_assert(stmt.body, asserting_funcs, local_funcs, nonempty_names)
            and _block_has_unconditional_assert(stmt.orelse, asserting_funcs, local_funcs, nonempty_names)
        )
    if isinstance(stmt, (ast.For, ast.AsyncFor)):
        return is_nonempty_literal_iter(stmt.iter, nonempty_names) and _block_has_unconditional_assert(
            stmt.body, asserting_funcs, local_funcs, nonempty_names
        )
    return False


def _block_has_unconditional_assert(
    stmts: list[ast.stmt],
    asserting_funcs: set[str],
    local_funcs: set[str],
    nonempty_names: set[str],
) -> bool:
    local_nonempty = set(nonempty_names)
    for stmt in stmts:
        if isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            return False
        if _stmt_is_unconditional_assert(stmt, asserting_funcs, local_funcs, local_nonempty):
            return True
        if isinstance(stmt, ast.If) and _contains_early_exit(stmt):
            return False
        update_nonempty(stmt, local_nonempty)
    return False


def _block_always_terminates(stmts: list[ast.stmt]) -> bool:
    for stmt in stmts:
        if isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            return True
        if isinstance(stmt, ast.If) and stmt.orelse:
            if _block_always_terminates(stmt.body) and _block_always_terminates(stmt.orelse):
                return True
    return False


def _check_unreachable_in_block(stmts: list[ast.stmt], rel: str, errors: list[str]) -> None:
    terminated = False
    for stmt in stmts:
        if terminated:
            errors.append(f"{rel}:{stmt.lineno}: unreachable statement after terminator in test")
            break
        if isinstance(stmt, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            terminated = True
            continue
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        for attr in ("body", "orelse", "finalbody"):
            child = getattr(stmt, attr, None)
            if isinstance(child, list):
                _check_unreachable_in_block(child, rel, errors)
        if isinstance(stmt, _TRY_TYPES):
            for h in stmt.handlers:
                _check_unreachable_in_block(h.body, rel, errors)
        if isinstance(stmt, ast.Match):
            for case in stmt.cases:
                _check_unreachable_in_block(case.body, rel, errors)
        if isinstance(stmt, ast.If) and stmt.orelse:
            if _block_always_terminates(stmt.body) and _block_always_terminates(stmt.orelse):
                terminated = True


def _fn_param_names(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    names = {a.arg for a in (*fn.args.posonlyargs, *fn.args.args, *fn.args.kwonlyargs)}
    if fn.args.vararg:
        names.add(fn.args.vararg.arg)
    if fn.args.kwarg:
        names.add(fn.args.kwarg.arg)
    return names


def _compute_unconditional_helpers(
    funcs: dict[str, ast.FunctionDef | ast.AsyncFunctionDef],
    module_nonempty: set[str],
) -> set[str]:
    local_funcs = set(funcs)
    uncond: set[str] = set()
    changed = True
    while changed:
        changed = False
        for name, fn in funcs.items():
            if name in uncond:
                continue
            scoped_nonempty = module_nonempty - _fn_param_names(fn)
            if _block_has_unconditional_assert(fn.body, uncond, local_funcs, scoped_nonempty):
                uncond.add(name)
                changed = True
    return uncond


def _is_raises_with(stmt: ast.With | ast.AsyncWith) -> bool:
    for item in stmt.items:
        if isinstance(item.context_expr, ast.Call):
            fn = item.context_expr.func
            name = fn.attr if isinstance(fn, ast.Attribute) else (fn.id if isinstance(fn, ast.Name) else "")
            if name in {"assertRaises", "assertRaisesRegex", "raises"}:
                return True
    return False


def _scan_expr_anti_patterns(
    stmts: list[ast.stmt],
    rel: str,
    qual_name: str,
    in_raises: bool,
    errors: list[str],
) -> None:
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        if isinstance(stmt, ast.Expr):
            if isinstance(stmt.value, ast.Compare) and not in_raises:
                errors.append(
                    f"{rel}:{stmt.lineno}: bare comparison statement without 'assert' in '{qual_name}'"
                )
            elif isinstance(stmt.value, ast.Attribute) and stmt.value.attr in _MOCK_ASSERT_ATTRS:
                errors.append(
                    f"{rel}:{stmt.lineno}: uncalled mock assertion attribute '.{stmt.value.attr}' in '{qual_name}'"
                )
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _scan_expr_anti_patterns(stmt.body, rel, qual_name, in_raises or _is_raises_with(stmt), errors)
        else:
            for attr in ("body", "orelse", "finalbody"):
                child = getattr(stmt, attr, None)
                if isinstance(child, list):
                    _scan_expr_anti_patterns(child, rel, qual_name, in_raises, errors)
            if isinstance(stmt, _TRY_TYPES):
                for h in stmt.handlers:
                    _scan_expr_anti_patterns(h.body, rel, qual_name, in_raises, errors)
            if isinstance(stmt, ast.Match):
                for case in stmt.cases:
                    _scan_expr_anti_patterns(case.body, rel, qual_name, in_raises, errors)


def check_py_parity_issues(
    tree: ast.Module,
    rel: str,
    test_groups: list[
        tuple[
            dict[str, ast.FunctionDef | ast.AsyncFunctionDef],
            list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]],
        ]
    ],
    errors: list[str],
) -> None:
    seen_mod: dict[str, int] = {}
    seen_cls_names: dict[str, int] = {}
    module_nonempty: set[str] = set()
    for item in tree.body:
        if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and item.name.startswith("test_"):
            if item.name in seen_mod:
                errors.append(
                    f"{rel}:{item.lineno}: duplicate test '{item.name}' shadows definition at line {seen_mod[item.name]}"
                )
            seen_mod[item.name] = item.lineno
        elif isinstance(item, ast.ClassDef):
            if item.name.startswith("Test"):
                if item.name in seen_cls_names:
                    errors.append(
                        f"{rel}:{item.lineno}: duplicate test class '{item.name}' shadows definition at line {seen_cls_names[item.name]}"
                    )
                seen_cls_names[item.name] = item.lineno
            seen_cls: dict[str, int] = {}
            for member in item.body:
                if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef)) and member.name.startswith("test_"):
                    if member.name in seen_cls:
                        errors.append(
                            f"{rel}:{member.lineno}: duplicate test '{item.name}.{member.name}' "
                            f"shadows definition at line {seen_cls[member.name]}"
                        )
                    seen_cls[member.name] = member.lineno
        else:
            update_nonempty(item, module_nonempty)

    for scope_funcs, tests in test_groups:
        uncond_funcs = _compute_unconditional_helpers(scope_funcs, module_nonempty)
        local_funcs = set(scope_funcs)
        for qual_name, fn in tests:
            _check_unreachable_in_block(fn.body, rel, errors)
            _scan_expr_anti_patterns(fn.body, rel, qual_name, False, errors)
            scoped_nonempty = module_nonempty - _fn_param_names(fn)
            if not _block_has_unconditional_assert(fn.body, uncond_funcs, local_funcs, scoped_nonempty):
                errors.append(
                    f"{rel}:{fn.lineno}: test '{qual_name}' only asserts inside unguarded conditional/loop"
                )
