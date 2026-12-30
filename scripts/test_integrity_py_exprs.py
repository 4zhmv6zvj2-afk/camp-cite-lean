#!/usr/bin/env python3
"""Expression-level tautology and non-empty iterable helpers for Gate 7b."""

from __future__ import annotations

import ast

_COMPLEMENT_OPS: frozenset[tuple[type[ast.cmpop], type[ast.cmpop]]] = frozenset(
    {
        (ast.Eq, ast.NotEq),
        (ast.NotEq, ast.Eq),
        (ast.Is, ast.IsNot),
        (ast.IsNot, ast.Is),
        (ast.In, ast.NotIn),
        (ast.NotIn, ast.In),
        (ast.Lt, ast.GtE),
        (ast.GtE, ast.Lt),
        (ast.LtE, ast.Gt),
        (ast.Gt, ast.LtE),
    }
)
_SHRINK_METHODS = frozenset({"clear", "pop", "remove"})


def _is_len_call(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "len"
        and len(node.args) == 1
        and not node.keywords
    )


def _is_zero_int(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and type(node.value) is int and node.value == 0


def _is_empty_str(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and node.value == ""


def is_vacuous_compare(node: ast.AST, expect_truthy: bool = True) -> str | None:
    if not isinstance(node, ast.Compare) or len(node.ops) != 1 or len(node.comparators) != 1:
        return None
    op, left, right = node.ops[0], node.left, node.comparators[0]
    if expect_truthy:
        if isinstance(op, ast.GtE) and _is_len_call(left) and _is_zero_int(right):
            return "vacuous 'len(...) >= 0'"
        if isinstance(op, ast.LtE) and _is_zero_int(left) and _is_len_call(right):
            return "vacuous '0 <= len(...)'"
        if isinstance(op, ast.In) and _is_empty_str(left):
            return "vacuous empty-string membership '\"\" in ...'"
    else:
        if isinstance(op, ast.Lt) and _is_len_call(left) and _is_zero_int(right):
            return "vacuous 'len(...) < 0'"
        if isinstance(op, ast.Gt) and _is_zero_int(left) and _is_len_call(right):
            return "vacuous '0 > len(...)'"
        if isinstance(op, ast.NotIn) and _is_empty_str(left):
            return "vacuous empty-string check '\"\" not in ...'"
    return None


def is_vacuous_binary_assert(name: str, left: ast.AST, right: ast.AST) -> str | None:
    if name == "assertIn" and _is_empty_str(left):
        return "vacuous empty-string 'assertIn(\"\", ...)'"
    if (name == "assertGreaterEqual" and _is_len_call(left) and _is_zero_int(right)) or (
        name == "assertLessEqual" and _is_zero_int(left) and _is_len_call(right)
    ):
        return f"vacuous '{name}' comparing len(...) against 0"
    return None


def _are_complements(a: ast.AST, b: ast.AST) -> bool:
    if isinstance(a, ast.UnaryOp) and isinstance(a.op, ast.Not) and ast.dump(a.operand) == ast.dump(b):
        return True
    if isinstance(b, ast.UnaryOp) and isinstance(b.op, ast.Not) and ast.dump(b.operand) == ast.dump(a):
        return True
    if (
        isinstance(a, ast.Compare)
        and isinstance(b, ast.Compare)
        and len(a.ops) == 1
        and len(b.ops) == 1
        and len(a.comparators) == 1
        and len(b.comparators) == 1
        and ast.dump(a.left) == ast.dump(b.left)
        and ast.dump(a.comparators[0]) == ast.dump(b.comparators[0])
        and (type(a.ops[0]), type(b.ops[0])) in _COMPLEMENT_OPS
    ):
        return True
    return False


def is_complementary_boolop(node: ast.AST, expect_op: type[ast.boolop] = ast.Or) -> bool:
    if not isinstance(node, ast.BoolOp) or not isinstance(node.op, expect_op):
        return False
    vals = node.values
    for i in range(len(vals)):
        for j in range(i + 1, len(vals)):
            if _are_complements(vals[i], vals[j]):
                return True
    return False


def is_nonempty_literal_iter(node: ast.AST, nonempty_names: set[str]) -> bool:
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return any(
            not isinstance(e, ast.Starred) or is_nonempty_literal_iter(e.value, nonempty_names)
            for e in node.elts
        )
    if isinstance(node, ast.Dict):
        return any(
            k is not None or is_nonempty_literal_iter(v, nonempty_names)
            for k, v in zip(node.keys, node.values)
        )
    if isinstance(node, ast.Name):
        return node.id in nonempty_names
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
        if node.func.id == "range" and node.args:
            if len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and type(node.args[0].value) is int:
                return node.args[0].value > 0
            if len(node.args) == 2 and all(
                isinstance(a, ast.Constant) and type(a.value) is int for a in node.args
            ):
                return node.args[0].value < node.args[1].value
        if node.func.id in {"enumerate", "reversed", "sorted"} and node.args:
            return is_nonempty_literal_iter(node.args[0], nonempty_names)
    return False


def _target_names(node: ast.AST) -> set[str]:
    names: set[str] = set()
    if isinstance(node, ast.Name):
        names.add(node.id)
    elif isinstance(node, (ast.Tuple, ast.List)):
        for elt in node.elts:
            names.update(_target_names(elt))
    elif isinstance(node, ast.Starred):
        names.update(_target_names(node.value))
    return names


def _mutated_names_in_subtree(node: ast.AST) -> set[str]:
    names: set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Assign):
            for tgt in sub.targets:
                names.update(_target_names(tgt))
        elif isinstance(sub, (ast.AnnAssign, ast.AugAssign)):
            names.update(_target_names(sub.target))
        elif isinstance(sub, ast.Delete):
            for tgt in sub.targets:
                names.update(_target_names(tgt))
        elif (
            isinstance(sub, ast.Call)
            and isinstance(sub.func, ast.Attribute)
            and sub.func.attr in _SHRINK_METHODS
            and isinstance(sub.func.value, ast.Name)
        ):
            names.add(sub.func.value.id)
    return names


def update_nonempty(stmt: ast.stmt, local_nonempty: set[str]) -> None:
    if isinstance(stmt, ast.Assign):
        if len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            name = stmt.targets[0].id
            if is_nonempty_literal_iter(stmt.value, local_nonempty):
                local_nonempty.add(name)
            else:
                local_nonempty.discard(name)
        else:
            for tgt in stmt.targets:
                local_nonempty.difference_update(_target_names(tgt))
    elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
        if stmt.value is not None and is_nonempty_literal_iter(stmt.value, local_nonempty):
            local_nonempty.add(stmt.target.id)
        else:
            local_nonempty.discard(stmt.target.id)
    elif isinstance(stmt, ast.AugAssign):
        local_nonempty.difference_update(_target_names(stmt.target))
    elif isinstance(stmt, ast.Delete):
        for tgt in stmt.targets:
            local_nonempty.difference_update(_target_names(tgt))
    elif (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Call)
        and isinstance(stmt.value.func, ast.Attribute)
        and isinstance(stmt.value.func.value, ast.Name)
    ):
        if stmt.value.func.attr == "append" and len(stmt.value.args) == 1:
            local_nonempty.add(stmt.value.func.value.id)
        elif stmt.value.func.attr in _SHRINK_METHODS:
            local_nonempty.discard(stmt.value.func.value.id)
    elif not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        local_nonempty.difference_update(_mutated_names_in_subtree(stmt))
