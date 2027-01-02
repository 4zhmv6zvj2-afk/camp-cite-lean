#!/usr/bin/env python3
"""Strict golden-vector loading and allowlist/style verification for traceability gates."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Callable

GoldenVecInfo = tuple[str | None, set[str]]
GoldenCache = dict[str, tuple[dict[str, GoldenVecInfo] | None, str | None]]
PathChecker = Callable[[Path, str, str | None], tuple[Path | None, str | None]]


def _parse_golden_payload(
    golden_file: str,
    payload: object,
) -> tuple[dict[str, GoldenVecInfo] | None, str | None]:
    if not isinstance(payload, dict):
        return None, f"goldenFile '{golden_file}' top-level value must be a JSON object"
    if payload.get("schemaVersion") != 1:
        return None, f"goldenFile '{golden_file}': 'schemaVersion' must equal 1"
    vectors = payload.get("vectors")
    if not isinstance(vectors, list):
        return None, f"goldenFile '{golden_file}' missing 'vectors' list"
    vec_map: dict[str, GoldenVecInfo] = {}
    for idx, vec in enumerate(vectors):
        if not isinstance(vec, dict):
            return None, f"goldenFile '{golden_file}': vectors[{idx}] must be a JSON object"
        name = vec.get("name")
        if not isinstance(name, str) or not name.strip():
            return None, f"goldenFile '{golden_file}': vectors[{idx}] missing non-empty string 'name'"
        if name in vec_map:
            return None, f"goldenFile '{golden_file}': duplicate vector name '{name}'"
        inp = vec.get("input")
        if not isinstance(inp, dict):
            return None, f"goldenFile '{golden_file}': vector '{name}' missing JSON object 'input'"
        raw_style = inp.get("style")
        if raw_style is not None and not isinstance(raw_style, str):
            return None, f"goldenFile '{golden_file}': vector '{name}' has non-string input.style"
        recs = inp.get("records")
        if not isinstance(recs, list):
            return None, f"goldenFile '{golden_file}': vector '{name}' missing list input.records"
        secs: set[str] = set()
        for r_idx, rec in enumerate(recs):
            if not isinstance(rec, dict):
                return (
                    None,
                    f"goldenFile '{golden_file}': vector '{name}' input.records[{r_idx}] must be a JSON object",
                )
            sec = rec.get("section")
            if isinstance(sec, str):
                secs.add(sec)
        vec_map[name] = (raw_style, secs)
    return vec_map, None


def load_golden_vectors(
    root: Path,
    golden_file: str,
    golden_cache: GoldenCache,
    check_path: PathChecker,
) -> tuple[dict[str, GoldenVecInfo] | None, str | None]:
    if golden_file in golden_cache:
        return golden_cache[golden_file]
    g_path, g_err = check_path(root, golden_file, "Tests")
    if g_err:
        res: tuple[dict[str, GoldenVecInfo] | None, str | None] = (None, f"goldenFile {g_err}")
    elif g_path is None or not g_path.is_file():
        res = (None, f"goldenFile '{golden_file}' does not exist")
    else:
        try:
            payload = json.loads(g_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            res = (None, f"goldenFile '{golden_file}' could not be loaded: {exc}")
        else:
            res = _parse_golden_payload(golden_file, payload)
    golden_cache[golden_file] = res
    return res


def _style_matches(actual: str | None, expected: str | frozenset[str]) -> bool:
    if isinstance(expected, frozenset):
        return any(_style_matches(actual, item) for item in expected)
    if expected == "harvard_ctr":
        return actual is None or actual == "harvard_ctr"
    return actual == expected


def _format_expected_style(expected: str | frozenset[str]) -> str:
    if isinstance(expected, frozenset):
        return f"one of {sorted(expected)!r}"
    return f"'{expected}'"


def check_entry_golden_vectors(
    root: Path,
    entry: dict[str, object],
    golden_cache: GoldenCache,
    errors: list[str],
    check_path: PathChecker,
    allowed_golden_files: tuple[str, ...] | None = None,
    expected_style: str | frozenset[str] | None = None,
) -> None:
    eid = str(entry["id"])
    golden_file = entry.get("goldenFile")
    raw_vecs = entry.get("goldenVectors")
    golden_vecs = [v for v in raw_vecs if isinstance(v, str) and v.strip()] if isinstance(raw_vecs, list) else []
    has_gfile = isinstance(golden_file, str) and bool(golden_file.strip())
    if not golden_vecs and not has_gfile:
        return
    if not has_gfile:
        errors.append(f"{eid}: lists goldenVectors {golden_vecs} without a 'goldenFile'")
        return
    gfile_str = str(golden_file)
    _, path_err = check_path(root, gfile_str, "Tests")
    if path_err:
        errors.append(f"{eid}: goldenFile {path_err}")
        return
    if allowed_golden_files is not None and gfile_str not in allowed_golden_files:
        errors.append(
            f"{eid}: goldenFile '{gfile_str}' is not in allowed golden files {list(allowed_golden_files)}"
        )
        return
    vec_map, g_err = load_golden_vectors(root, gfile_str, golden_cache, check_path)
    if g_err or vec_map is None:
        errors.append(f"{eid}: {g_err}")
        return
    is_leaf = entry.get("kind") == "leaf"
    for vec_name in golden_vecs:
        if vec_name not in vec_map:
            errors.append(f"{eid}: golden vector '{vec_name}' not found in '{gfile_str}'")
            continue
        vec_style, vec_secs = vec_map[vec_name]
        if expected_style is not None and not _style_matches(vec_style, expected_style):
            errors.append(
                f"{eid}: golden vector '{vec_name}' in '{gfile_str}' has style {vec_style!r}, "
                f"expected {_format_expected_style(expected_style)}"
            )
        if is_leaf and eid not in vec_secs:
            errors.append(
                f"{eid}: golden vector '{vec_name}' in '{gfile_str}' has no input record with section '{eid}'"
            )
