#!/usr/bin/env python3
"""Shared helpers for CTR 13th (Gate 9), APA 7th (Gate 9b), and Harvard AU (Gate 9c) traceability parity checks."""

from __future__ import annotations

import json
import re
from pathlib import Path

CODE_ARM_RE = re.compile(r'^\s*\|\s*(.+?)\s*=>\s*"([^"]+)"\s*$')
PARSE_ARM_RE = re.compile(r'^\s*\|\s*"([^"]+)"\s*=>\s*some\s*\((.+?)\)\s*$')
PARSE_SIMPLE_ARM_RE = re.compile(r'^\s*\|\s*"([^"]+)"\s*=>\s*some\s+(\.[A-Za-z0-9_]+)\s*$')
UNSUP_ARM_RE = re.compile(r"^\s*\|\s*(.+?)\s*=>\s*true\s*$")
CODE_FALLBACK_RE = re.compile(r"^\|\s*\.explicitlyUnsupported\s+\w+\s*=>\s*\w+\.val\s*$")
PARSE_FALLBACK_RE = re.compile(r"^\|\s*_\s*=>\s*none\s*$")
UNSUP_FALLBACK_RE = re.compile(r"^\|\s*(?:\.explicitlyUnsupported\s+_\s*=>\s*true|_\s*=>\s*false)\s*$")
DEF_BOUNDARY_RE = re.compile(r"^(?:def|theorem|example|inductive|structure|end|namespace)\b")


def norm_ws(value: str) -> str:
    return " ".join(value.split())


def scan_section_file(
    path: Path,
    code_map: dict[str, str],
    parse_map: dict[str, str],
    unsup_set: set[str],
    errors: list[str],
) -> None:
    label = path.name
    mode: str | None = None
    for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith(("def code ", "def code:")):
            mode = "code"
            continue
        if stripped.startswith(("def parse ", "def parse(")):
            mode = "parse"
            continue
        if stripped.startswith(("def isUnsupported ", "def isUnsupported:")):
            mode = "unsup"
            continue
        if mode and stripped and not stripped.startswith(("|", "match ", "--")) and DEF_BOUNDARY_RE.match(stripped):
            mode = None
            continue
        if mode in ("code", "parse", "unsup") and stripped.startswith("|"):
            if mode == "code":
                m = CODE_ARM_RE.match(line)
                if m:
                    ctor, sec_id = norm_ws(m.group(1)), m.group(2)
                    if sec_id in code_map:
                        errors.append(f"{label} line {lineno}: duplicate code string '{sec_id}' in def code")
                    code_map[sec_id] = ctor
                elif not CODE_FALLBACK_RE.match(stripped):
                    errors.append(f"{label} line {lineno}: unrecognized arm in `def code`: {stripped}")
            elif mode == "parse":
                m = PARSE_ARM_RE.match(line) or PARSE_SIMPLE_ARM_RE.match(line)
                if m:
                    sec_id, ctor = m.group(1), norm_ws(m.group(2))
                    if sec_id in parse_map:
                        errors.append(f"{label} line {lineno}: duplicate code string '{sec_id}' in def parse")
                    parse_map[sec_id] = ctor
                elif not PARSE_FALLBACK_RE.match(stripped):
                    errors.append(f"{label} line {lineno}: unrecognized arm in `def parse`: {stripped}")
            else:
                if UNSUP_FALLBACK_RE.match(stripped):
                    continue
                m = UNSUP_ARM_RE.match(line)
                if m:
                    for raw_ctor in m.group(1).split("|"):
                        ctor = norm_ws(raw_ctor)
                        if ctor in unsup_set:
                            errors.append(f"{label} line {lineno}: duplicate constructor '{ctor}' in def isUnsupported")
                        unsup_set.add(ctor)
                else:
                    errors.append(f"{label} line {lineno}: unrecognized arm in `def isUnsupported`: {stripped}")
        elif mode in ("code", "parse", "unsup") and stripped and not stripped.startswith(("match ", "--")):
            errors.append(f"{label} line {lineno}: unexpected syntax in `def {mode}`: {stripped}")


def parse_section_files(
    root: Path,
    rel_dir: Path,
    filenames: tuple[str, ...],
    type_label: str,
) -> tuple[dict[str, str], dict[str, str], set[str], list[str]]:
    errors: list[str] = []
    code_map: dict[str, str] = {}
    parse_map: dict[str, str] = {}
    unsup_set: set[str] = set()
    base_dir = root / rel_dir
    existing = [base_dir / name for name in filenames if (base_dir / name).is_file()]
    if not existing:
        return {}, {}, set(), [f"{(rel_dir / 'Section.lean').as_posix()} is missing"]
    for path in existing:
        scan_section_file(path, code_map, parse_map, unsup_set, errors)
    if not code_map:
        errors.append(f"{type_label}: could not find any string arms in `def code`")
    if not parse_map:
        errors.append(f"{type_label}: could not find any string arms in `def parse`")
    for sec_id, ctor in sorted(code_map.items()):
        if sec_id not in parse_map:
            errors.append(f"{type_label}: '{sec_id}' ({ctor}) is in `def code` but missing from `def parse`")
        elif parse_map[sec_id] != ctor:
            errors.append(
                f"{type_label}: '{sec_id}' constructor mismatch between `def code` ({ctor}) and `def parse` ({parse_map[sec_id]})"
            )
    for sec_id, ctor in sorted(parse_map.items()):
        if sec_id not in code_map:
            errors.append(f"{type_label}: '{sec_id}' ({ctor}) is in `def parse` but missing from `def code`")
    return code_map, parse_map, unsup_set, errors


def decl_exists(text: str, name: str) -> bool:
    return bool(re.search(rf"(?m)^(?:private\s+)?(?:theorem|example)\s+{re.escape(name)}\b", text))


def check_common_entry_fields(
    entry: dict[str, object],
    idx: int,
    ledger_rel: Path,
    seen_ids: set[str],
    seen_ctors: dict[str, str],
    errors: list[str],
) -> str | None:
    eid = entry.get("id")
    if not isinstance(eid, str) or not eid.strip():
        errors.append(f"entry[{idx}]: missing or empty 'id'")
        return None
    if eid in seen_ids:
        errors.append(f"duplicate id '{eid}' in {ledger_rel.as_posix()}")
    seen_ids.add(eid)
    title = entry.get("title")
    if not isinstance(title, str) or not title.strip():
        errors.append(f"{eid}: 'title' must be a non-empty string")
    ctor = entry.get("constructor")
    if ctor is not None:
        if not isinstance(ctor, str) or not ctor.strip():
            errors.append(f"{eid}: 'constructor' must be null or a non-empty string")
        else:
            norm = norm_ws(ctor)
            if norm in seen_ctors:
                errors.append(f"duplicate constructor '{norm}' used by '{seen_ctors[norm]}' and '{eid}'")
            seen_ctors[norm] = eid
    cross_refs = entry.get("crossRefs")
    if not isinstance(cross_refs, list) or any(not isinstance(r, str) for r in cross_refs):
        errors.append(f"{eid}: 'crossRefs' must be a list of entry ID strings")
    proof_names = entry.get("proofNames")
    if not isinstance(proof_names, list) or any(not isinstance(n, str) or not n.strip() for n in proof_names):
        errors.append(f"{eid}: 'proofNames' must be a list of non-empty declaration names")
    golden_file = entry.get("goldenFile")
    if golden_file is not None and (not isinstance(golden_file, str) or not golden_file.strip()):
        errors.append(f"{eid}: 'goldenFile' must be null or a non-empty relative path under Tests/")
    golden_vecs = entry.get("goldenVectors")
    if golden_vecs is not None and (
        not isinstance(golden_vecs, list) or any(not isinstance(v, str) or not v.strip() for v in golden_vecs)
    ):
        errors.append(f"{eid}: 'goldenVectors' must be null or a list of non-empty vector names")
    return eid


def check_contained_rel_path(
    root: Path,
    rel_str: str,
    allowed_prefix: str | None = None,
) -> tuple[Path | None, str | None]:
    if not rel_str or "\x00" in rel_str or "\\" in rel_str:
        return None, f"path '{rel_str}' is empty or contains invalid separators"
    rel_path = Path(rel_str)
    if rel_path.is_absolute() or rel_str.startswith("/") or bool(rel_path.drive) or re.match(r"^[A-Za-z]:", rel_str):
        return None, f"absolute path '{rel_str}' is forbidden"
    if ".." in rel_path.parts:
        return None, f"path traversal '..' in '{rel_str}' is forbidden"
    if allowed_prefix is not None:
        pref_parts = Path(allowed_prefix).parts
        if rel_path.parts[: len(pref_parts)] != pref_parts or len(rel_path.parts) <= len(pref_parts):
            return None, f"path '{rel_str}' must be under '{allowed_prefix}/'"
    cur = root
    for part in rel_path.parts:
        cur = cur / part
        if cur.is_symlink():
            return None, f"symlink component '{part}' in '{rel_str}' is forbidden"
    root_resolved = root.resolve()
    allowed_dir = (root / allowed_prefix).resolve() if allowed_prefix else root_resolved
    cand_resolved = cur.resolve()
    if not cand_resolved.is_relative_to(root_resolved) or not cand_resolved.is_relative_to(allowed_dir):
        return None, f"path '{rel_str}' resolves outside allowed directory"
    return cand_resolved, None


def entry_has_verification(entry: dict[str, object]) -> bool:
    pnames = entry.get("proofNames")
    gvecs = entry.get("goldenVectors")
    has_proofs = isinstance(pnames, list) and any(isinstance(n, str) and n.strip() for n in pnames)
    has_golden = isinstance(gvecs, list) and any(isinstance(v, str) and v.strip() for v in gvecs)
    return has_proofs or has_golden


def load_golden_vectors(
    root: Path,
    golden_file: str,
    golden_cache: dict[str, tuple[dict[str, set[str]] | None, str | None]],
) -> tuple[dict[str, set[str]] | None, str | None]:
    if golden_file in golden_cache:
        return golden_cache[golden_file]
    g_path, g_err = check_contained_rel_path(root, golden_file, "Tests")
    if g_err:
        res: tuple[dict[str, set[str]] | None, str | None] = (None, f"goldenFile {g_err}")
    elif g_path is None or not g_path.is_file():
        res = (None, f"goldenFile '{golden_file}' does not exist")
    else:
        try:
            payload = json.loads(g_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            res = (None, f"goldenFile '{golden_file}' is invalid JSON: {exc}")
        else:
            vectors = payload.get("vectors") if isinstance(payload, dict) else None
            if not isinstance(vectors, list):
                res = (None, f"goldenFile '{golden_file}' missing 'vectors' list")
            else:
                vec_map: dict[str, set[str]] = {}
                for vec in vectors:
                    if not isinstance(vec, dict) or not isinstance(vec.get("name"), str):
                        continue
                    inp = vec.get("input")
                    recs = inp.get("records") if isinstance(inp, dict) else None
                    secs: set[str] = set()
                    if isinstance(recs, list):
                        for rec in recs:
                            if isinstance(rec, dict) and isinstance(rec.get("section"), str):
                                secs.add(rec["section"])
                    vec_map[vec["name"]] = secs
                res = (vec_map, None)
    golden_cache[golden_file] = res
    return res


def check_entry_golden_vectors(
    root: Path,
    entry: dict[str, object],
    golden_cache: dict[str, tuple[dict[str, set[str]] | None, str | None]],
    errors: list[str],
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
    vec_map, g_err = load_golden_vectors(root, str(golden_file), golden_cache)
    if g_err or vec_map is None:
        errors.append(f"{eid}: {g_err}")
        return
    is_leaf = entry.get("kind") == "leaf"
    for vec_name in golden_vecs:
        if vec_name not in vec_map:
            errors.append(f"{eid}: golden vector '{vec_name}' not found in '{golden_file}'")
        elif is_leaf and eid not in vec_map[vec_name]:
            errors.append(
                f"{eid}: golden vector '{vec_name}' in '{golden_file}' has no input record with section '{eid}'"
            )


def check_entry_proofs(
    root: Path,
    entry: dict[str, object],
    require_proof_module: bool,
    leaf_label: str,
    file_cache: dict[str, str],
    errors: list[str],
    proof_prefix: str | None = None,
    module_prefix: str | None = None,
    golden_cache: dict[str, tuple[dict[str, set[str]] | None, str | None]] | None = None,
) -> None:
    eid = str(entry["id"])
    status = entry.get("status")
    module = entry.get("module")
    proof_module = entry.get("proofModule")
    golden_file = entry.get("goldenFile")
    raw_names = entry.get("proofNames")
    proof_names = [n for n in raw_names if isinstance(n, str) and n.strip()] if isinstance(raw_names, list) else []
    if isinstance(module, str) and module:
        mod_path, mod_err = check_contained_rel_path(root, module, module_prefix)
        if mod_err:
            errors.append(f"{eid}: module {mod_err}")
        elif status == "implemented" and (mod_path is None or not mod_path.is_file()):
            errors.append(f"{eid}: implemented module '{module}' does not exist")
    has_proof_module = isinstance(proof_module, str) and bool(proof_module.strip())
    has_golden_file = isinstance(golden_file, str) and bool(golden_file.strip())
    check_entry_golden_vectors(root, entry, golden_cache if golden_cache is not None else {}, errors)
    if require_proof_module and not has_proof_module and not has_golden_file:
        errors.append(f"{eid}: implemented {leaf_label} must specify 'proofModule' or 'goldenFile'")
        return
    if not proof_names and not has_proof_module:
        return
    if not has_proof_module:
        errors.append(f"{eid}: lists proofNames {proof_names} without a 'proofModule'")
        return
    proof_path, proof_err = check_contained_rel_path(root, str(proof_module), proof_prefix)
    if proof_err:
        errors.append(f"{eid}: proofModule {proof_err}")
        return
    if not proof_names:
        return
    if proof_path is None or not proof_path.is_file():
        errors.append(f"{eid}: proofModule '{proof_module}' does not exist")
        return
    if str(proof_module) not in file_cache:
        file_cache[str(proof_module)] = proof_path.read_text(encoding="utf-8")
    for name in proof_names:
        if not decl_exists(file_cache[str(proof_module)], name):
            errors.append(f"{eid}: proof declaration '{name}' not found in '{proof_module}'")


def check_cross_refs(entries: list[object], seen_ids: set[str], errors: list[str]) -> None:
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        refs = entry.get("crossRefs")
        if isinstance(refs, list):
            for ref in refs:
                if isinstance(ref, str) and ref not in seen_ids:
                    errors.append(f"{entry['id']}: crossRef target '{ref}' does not exist in ledger")


def check_ctor_and_unsup_parity(
    ctor_entries: dict[str, str | None],
    unsup_ledger_ctors: dict[str, str],
    code_map: dict[str, str],
    unsup_set: set[str],
    type_label: str,
    errors: list[str],
) -> None:
    for eid, ctor in sorted(ctor_entries.items()):
        if eid not in code_map:
            errors.append(f"{eid}: present in ledger but missing from {type_label} `def code`")
        elif ctor is not None and code_map[eid] != ctor:
            errors.append(
                f"{eid}: constructor mismatch — ledger has '{ctor}', {type_label} has '{code_map[eid]}'"
            )
    for sec_id, ctor in sorted(code_map.items()):
        if sec_id not in ctor_entries:
            errors.append(
                f"{sec_id}: constructor '{ctor}' exists in {type_label} but is not a leaf/unsupported entry in ledger"
            )
    for eid, ctor in sorted(unsup_ledger_ctors.items()):
        if ctor not in unsup_set:
            errors.append(
                f"{eid}: explicitly_unsupported constructor '{ctor}' missing from {type_label} `def isUnsupported`"
            )
    ledger_unsup_vals = set(unsup_ledger_ctors.values())
    for ctor in sorted(unsup_set):
        if ctor not in ledger_unsup_vals:
            errors.append(f"{type_label} `def isUnsupported` marks '{ctor}' unsupported, but ledger does not")
