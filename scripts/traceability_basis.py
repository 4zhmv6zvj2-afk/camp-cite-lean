#!/usr/bin/env python3
"""Shared basis-ledger traceability validation skeleton for Gate 9c (Harvard AU) and Gate 9d (IEEE)."""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from traceability_common import (
    DEF_BOUNDARY_RE,
    GoldenCache,
    check_common_entry_fields,
    check_cross_refs,
    check_ctor_and_unsup_parity,
    check_entry_proofs,
    entry_has_golden_vectors,
    norm_ws,
    parse_section_files,
)

VALID_KINDS = {"rule", "leaf"}
VALID_STATUSES = {"implemented", "planned", "explicitly_unsupported"}
REQUIRED_TOP_KEYS = (
    "schemaVersion",
    "handbook",
    "basesCovered",
    "copyrightNotice",
    "entries",
)
CTOR_TOKEN_RE = re.compile(r"\.[A-Za-z0-9_]+")
WILDCARD_ARM_RE = re.compile(r"^\|\s*_\s*$")


@dataclass(frozen=True)
class BasisTraceabilityConfig:
    gate_name: str
    description: str
    ledger_rel: Path
    style_dir: Path
    section_files: tuple[str, ...]
    section_type_label: str
    proof_prefix: str
    module_prefix: str
    allowed_golden_files: tuple[str, ...]
    expected_style: str | frozenset[str] | None
    valid_bases: frozenset[str]
    required_bases: frozenset[str]
    lean_basis_map: tuple[tuple[str, str], ...]
    fix_hint: str
    allow_wildcard_basis: bool = False
    require_rule_proofs: bool = True
    required_toc_prefixes: tuple[str, ...] = ()


def parse_basis_map(
    root: Path,
    cfg: BasisTraceabilityConfig,
    errors: list[str],
) -> tuple[dict[str, str], str | None]:
    sec_path = root / cfg.style_dir / "Section.lean"
    if not sec_path.is_file():
        return {}, None
    lean_map = dict(cfg.lean_basis_map)
    basis_map: dict[str, str] = {}
    default_basis: str | None = None
    in_basis = False
    pending_ctors: list[str] = []
    for lineno, line in enumerate(sec_path.read_text(encoding="utf-8").splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith(("def basis ", "def basis:")):
            in_basis = True
            pending_ctors = []
            continue
        if in_basis and stripped and not stripped.startswith(("|", "match ", "--")) and DEF_BOUNDARY_RE.match(stripped):
            in_basis = False
            pending_ctors = []
            continue
        if not in_basis or not stripped or stripped.startswith(("match ", "--")):
            continue
        if not stripped.startswith("|"):
            errors.append(f"Section.lean line {lineno}: unexpected syntax in `def basis`: {stripped}")
            continue
        if "=>" in stripped:
            lhs, rhs = stripped.split("=>", 1)
            rhs_norm = norm_ws(rhs)
            if rhs_norm not in lean_map:
                errors.append(f"Section.lean line {lineno}: unrecognized basis target '{rhs_norm}'")
                pending_ctors = []
                continue
            target = lean_map[rhs_norm]
            if ".explicitlyUnsupported" in lhs:
                pending_ctors = []
                continue
            if WILDCARD_ARM_RE.match(lhs.strip()):
                if cfg.allow_wildcard_basis:
                    default_basis = target
                else:
                    errors.append(f"Section.lean line {lineno}: unexpected wildcard arm in `def basis`")
                pending_ctors = []
                continue
            arm_ctors = pending_ctors + CTOR_TOKEN_RE.findall(lhs)
            pending_ctors = []
            for ctor in arm_ctors:
                if ctor in basis_map:
                    errors.append(f"Section.lean line {lineno}: duplicate constructor '{ctor}' in `def basis`")
                basis_map[ctor] = target
        else:
            pending_ctors.extend(CTOR_TOKEN_RE.findall(stripped))
    if not basis_map and default_basis is None:
        errors.append(f"{cfg.section_type_label}: could not find any constructor or wildcard arms in `def basis`")
    return basis_map, default_basis


def _check_entry_fields(
    entry: dict[str, object],
    idx: int,
    cfg: BasisTraceabilityConfig,
    seen_ids: set[str],
    seen_ctors: dict[str, str],
    errors: list[str],
) -> None:
    eid = check_common_entry_fields(entry, idx, cfg.ledger_rel, seen_ids, seen_ctors, errors)
    if eid is None:
        return
    status = entry.get("status")
    allowed_bases = set(cfg.valid_bases) | ({"unsupported"} if status == "explicitly_unsupported" else set())
    for field, allowed in (
        ("basis", allowed_bases),
        ("kind", VALID_KINDS),
        ("status", VALID_STATUSES),
    ):
        val = entry.get(field)
        if not isinstance(val, str) or val not in allowed:
            errors.append(f"{eid}: invalid {field} {val!r}; allowed={sorted(allowed)}")


def _has_nonempty_rule_proofs(entry: dict[str, object]) -> bool:
    pmod = entry.get("proofModule")
    pnames = entry.get("proofNames")
    has_mod = isinstance(pmod, str) and bool(pmod.strip())
    has_names = isinstance(pnames, list) and any(isinstance(n, str) and n.strip() for n in pnames)
    return has_mod and has_names


def _entry_matches_prefix(eid: str, prefix: str) -> bool:
    return eid == prefix or eid.startswith(f"{prefix}_")


def validate_basis_traceability(
    root: Path,
    cfg: BasisTraceabilityConfig,
    strict_freeze: bool = False,
) -> tuple[list[str], dict[str, object]]:
    ledger_path = root / cfg.ledger_rel
    if not ledger_path.is_file():
        return [f"{cfg.ledger_rel.as_posix()} is missing"], {}
    try:
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"{cfg.ledger_rel.as_posix()} is invalid JSON: {exc}"], {}
    if not isinstance(ledger, dict):
        return [f"{cfg.ledger_rel.as_posix()}: top-level JSON value must be an object"], {}

    errors: list[str] = [
        f"{cfg.ledger_rel.as_posix()}: missing top-level key '{k}'" for k in REQUIRED_TOP_KEYS if k not in ledger
    ]
    if ledger.get("schemaVersion") != 1:
        errors.append(f"{cfg.ledger_rel.as_posix()}: 'schemaVersion' must equal 1")
    entries = ledger.get("entries")
    if not isinstance(entries, list) or not entries:
        return errors + [f"{cfg.ledger_rel.as_posix()}: 'entries' must be a non-empty list"], {}

    raw_covered = ledger.get("basesCovered")
    if not isinstance(raw_covered, list) or any(not isinstance(s, str) for s in raw_covered):
        errors.append(f"{cfg.ledger_rel.as_posix()}: 'basesCovered' must be a list of strings")
    else:
        missing_cov = sorted(cfg.required_bases - set(raw_covered))
        if missing_cov:
            errors.append(f"{cfg.ledger_rel.as_posix()}: basesCovered missing {missing_cov}")

    seen_ids: set[str] = set()
    seen_ctors: dict[str, str] = {}
    bases_present: set[str] = set()
    proof_cache: dict[str, str] = {}
    golden_cache: GoldenCache = {}
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"entry[{idx}]: must be a JSON object")
            continue
        _check_entry_fields(entry, idx, cfg, seen_ids, seen_ctors, errors)
        if isinstance(entry.get("basis"), str):
            bases_present.add(entry["basis"])

    missing_bases = sorted(cfg.required_bases - bases_present)
    if missing_bases:
        errors.append(f"missing required basis value(s) in ledger: {', '.join(missing_bases)}")

    check_cross_refs(entries, seen_ids, errors)
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        req_golden = entry.get("status") == "implemented" and entry.get("kind") == "leaf"
        check_entry_proofs(
            root,
            entry,
            req_golden,
            "leaf",
            proof_cache,
            errors,
            proof_prefix=cfg.proof_prefix,
            module_prefix=cfg.module_prefix,
            golden_cache=golden_cache,
            allowed_golden_files=cfg.allowed_golden_files,
            expected_style=cfg.expected_style,
        )
        if (
            cfg.require_rule_proofs
            and entry.get("status") == "implemented"
            and entry.get("kind") == "rule"
            and not _has_nonempty_rule_proofs(entry)
        ):
            errors.append(
                f"{entry['id']}: implemented rule entry must bind non-empty 'proofModule' and 'proofNames'"
            )

    code_map, _parse_map, unsup_set, sec_errors = parse_section_files(
        root, cfg.style_dir, cfg.section_files, cfg.section_type_label
    )
    errors.extend(sec_errors)
    basis_map, default_basis = parse_basis_map(root, cfg, errors)

    ctor_entries: dict[str, str | None] = {}
    unsup_ledger_ctors: dict[str, str] = {}
    leaf_ids: set[str] = set()
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        eid = entry["id"]
        ctor = norm_ws(entry["constructor"]) if isinstance(entry.get("constructor"), str) else None
        needs_ctor = entry.get("kind") == "leaf" or entry.get("status") == "explicitly_unsupported"
        if entry.get("kind") == "leaf":
            leaf_ids.add(eid)
        if needs_ctor:
            ctor_entries[eid] = ctor
            if ctor is None:
                errors.append(f"{eid}: leaf/unsupported entry must set non-null 'constructor'")
            else:
                if entry.get("status") == "explicitly_unsupported":
                    unsup_ledger_ctors[eid] = ctor
                lean_basis = basis_map.get(ctor, default_basis)
                if lean_basis is None:
                    errors.append(
                        f"{eid}: constructor '{ctor}' is missing from {cfg.section_type_label} `def basis`"
                    )
                elif entry.get("basis") != lean_basis:
                    errors.append(
                        f"{eid}: basis mismatch — ledger has '{entry.get('basis')}', "
                        f"{cfg.section_type_label}.basis has '{lean_basis}'"
                    )
        elif ctor is not None:
            errors.append(f"{eid}: rule entry must not set 'constructor' ({ctor})")

    check_ctor_and_unsup_parity(
        ctor_entries, unsup_ledger_ctors, code_map, unsup_set, cfg.section_type_label, errors
    )

    if cfg.required_toc_prefixes:
        missing_prefixes = [
            pref for pref in cfg.required_toc_prefixes if not any(_entry_matches_prefix(lid, pref) for lid in leaf_ids)
        ]
        if missing_prefixes:
            errors.append(
                f"missing required TOC section prefix(es) in ledger: {', '.join(missing_prefixes)}"
            )

    status_counts = Counter(
        e.get("status") for e in entries if isinstance(e, dict) and isinstance(e.get("status"), str)
    )
    impl_leaves = [
        e
        for e in entries
        if isinstance(e, dict)
        and isinstance(e.get("id"), str)
        and e.get("status") == "implemented"
        and e.get("kind") == "leaf"
    ]
    empty_impl_leaves = sorted(str(e["id"]) for e in impl_leaves if not entry_has_golden_vectors(e))
    planned_ids = sorted(
        str(e["id"])
        for e in entries
        if isinstance(e, dict) and isinstance(e.get("id"), str) and e.get("status") == "planned"
    )

    if strict_freeze:
        if planned_ids:
            errors.append(
                f"--strict-freeze: {len(planned_ids)} planned entries remain ({', '.join(planned_ids[:10])})"
            )
        if empty_impl_leaves:
            errors.append(
                f"--strict-freeze: {len(empty_impl_leaves)} implemented leaf entries "
                f"lack goldenFile/goldenVectors ({', '.join(empty_impl_leaves)})"
            )

    stats: dict[str, object] = {
        "total": len(entries),
        "implemented": status_counts["implemented"],
        "implemented_leaves": len(impl_leaves),
        "frozen_ctors": len(ctor_entries),
        "planned": status_counts["planned"],
        "explicitly_unsupported": status_counts["explicitly_unsupported"],
        "empty_proof_leaves": empty_impl_leaves,
    }
    return errors, stats


def run_basis_traceability_cli(
    cfg: BasisTraceabilityConfig,
    default_root: Path,
    argv: list[str] | None = None,
) -> int:
    parser = argparse.ArgumentParser(description=cfg.description)
    parser.add_argument("--root", type=Path, default=default_root)
    parser.add_argument(
        "--strict-freeze",
        action="store_true",
        help="Fail on planned or unproved implemented leaves.",
    )
    args = parser.parse_args(argv)
    errors, stats = validate_basis_traceability(
        args.root.resolve(), cfg, strict_freeze=args.strict_freeze
    )
    if errors:
        mode = " --strict-freeze" if args.strict_freeze else ""
        print(f"{cfg.gate_name}{mode}: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(cfg.fix_hint)
        return 1
    print(
        f"{cfg.gate_name}: PASS ({stats['total']} entries; "
        f"{stats['frozen_ctors']} frozen {cfg.section_type_label} ctors "
        f"[{stats['implemented_leaves']} implemented leaves, "
        f"{stats['explicitly_unsupported']} explicitly_unsupported], {stats['planned']} planned)"
    )
    return 0
