#!/usr/bin/env python3
"""Gate 9c: Verify parity of contracts/harvard-au-traceability.json with HarvardAUSection and proofs."""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter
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

ROOT = Path(__file__).resolve().parent.parent
LEDGER_REL = Path("contracts") / "harvard-au-traceability.json"
HARVARD_AU_DIR = Path("CampCite") / "HarvardAU"
SECTION_FILES = ("Section.lean",)
ALLOWED_GOLDEN_FILES = ("Tests/HarvardAUGoldenVectors.json",)
EXPECTED_STYLE = "harvard_au"

VALID_BASES = {"unsw_official", "agps6", "apa_adaptation", "aglc_adaptation"}
VALID_KINDS = {"rule", "leaf"}
VALID_STATUSES = {"implemented", "planned", "explicitly_unsupported"}
REQUIRED_BASES = {"unsw_official", "agps6", "apa_adaptation", "aglc_adaptation"}
REQUIRED_TOP_KEYS = (
    "schemaVersion",
    "handbook",
    "basesCovered",
    "copyrightNotice",
    "entries",
)

LEAN_BASIS_MAP = {
    ".unswOfficial": "unsw_official",
    ".agps6": "agps6",
    ".apaAdaptation": "apa_adaptation",
    ".aglcAdaptation": "aglc_adaptation",
    ".unsupported": "unsupported",
}
CTOR_TOKEN_RE = re.compile(r"\.[A-Za-z0-9_]+")


def parse_basis_map(root: Path, errors: list[str]) -> dict[str, str]:
    sec_path = root / HARVARD_AU_DIR / "Section.lean"
    if not sec_path.is_file():
        return {}
    basis_map: dict[str, str] = {}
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
            if rhs_norm not in LEAN_BASIS_MAP:
                errors.append(f"Section.lean line {lineno}: unrecognized basis target '{rhs_norm}'")
                pending_ctors = []
                continue
            target = LEAN_BASIS_MAP[rhs_norm]
            if ".explicitlyUnsupported" in lhs:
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
    if not basis_map:
        errors.append("HarvardAUSection: could not find any constructor arms in `def basis`")
    return basis_map


def _check_entry_fields(
    entry: dict[str, object],
    idx: int,
    seen_ids: set[str],
    seen_ctors: dict[str, str],
    errors: list[str],
) -> None:
    eid = check_common_entry_fields(entry, idx, LEDGER_REL, seen_ids, seen_ctors, errors)
    if eid is None:
        return
    status = entry.get("status")
    allowed_bases = VALID_BASES | ({"unsupported"} if status == "explicitly_unsupported" else set())
    for field, allowed in (
        ("basis", allowed_bases),
        ("kind", VALID_KINDS),
        ("status", VALID_STATUSES),
    ):
        val = entry.get(field)
        if not isinstance(val, str) or val not in allowed:
            errors.append(f"{eid}: invalid {field} {val!r}; allowed={sorted(allowed)}")


def validate_traceability(root: Path, strict_freeze: bool = False) -> tuple[list[str], dict[str, object]]:
    ledger_path = root / LEDGER_REL
    if not ledger_path.is_file():
        return [f"{LEDGER_REL.as_posix()} is missing"], {}
    try:
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"{LEDGER_REL.as_posix()} is invalid JSON: {exc}"], {}

    errors: list[str] = [
        f"{LEDGER_REL.as_posix()}: missing top-level key '{k}'" for k in REQUIRED_TOP_KEYS if k not in ledger
    ]
    if ledger.get("schemaVersion") != 1:
        errors.append(f"{LEDGER_REL.as_posix()}: 'schemaVersion' must equal 1")
    entries = ledger.get("entries")
    if not isinstance(entries, list) or not entries:
        return errors + [f"{LEDGER_REL.as_posix()}: 'entries' must be a non-empty list"], {}

    raw_covered = ledger.get("basesCovered")
    if not isinstance(raw_covered, list) or any(not isinstance(s, str) for s in raw_covered):
        errors.append(f"{LEDGER_REL.as_posix()}: 'basesCovered' must be a list of strings")
    else:
        missing_cov = sorted(REQUIRED_BASES - set(raw_covered))
        if missing_cov:
            errors.append(f"{LEDGER_REL.as_posix()}: basesCovered missing {missing_cov}")

    seen_ids: set[str] = set()
    seen_ctors: dict[str, str] = {}
    bases_present: set[str] = set()
    proof_cache: dict[str, str] = {}
    golden_cache: GoldenCache = {}
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"entry[{idx}]: must be a JSON object")
            continue
        _check_entry_fields(entry, idx, seen_ids, seen_ctors, errors)
        if isinstance(entry.get("basis"), str):
            bases_present.add(entry["basis"])

    missing_bases = sorted(REQUIRED_BASES - bases_present)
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
            proof_prefix="CampCite/HarvardAU/Proofs",
            module_prefix="CampCite/HarvardAU",
            golden_cache=golden_cache,
            allowed_golden_files=ALLOWED_GOLDEN_FILES,
            expected_style=EXPECTED_STYLE,
        )

    code_map, _parse_map, unsup_set, sec_errors = parse_section_files(
        root, HARVARD_AU_DIR, SECTION_FILES, "HarvardAUSection"
    )
    errors.extend(sec_errors)
    basis_map = parse_basis_map(root, errors)

    ctor_entries: dict[str, str | None] = {}
    unsup_ledger_ctors: dict[str, str] = {}
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        eid = entry["id"]
        ctor = norm_ws(entry["constructor"]) if isinstance(entry.get("constructor"), str) else None
        needs_ctor = entry.get("kind") == "leaf" or entry.get("status") == "explicitly_unsupported"
        if needs_ctor:
            ctor_entries[eid] = ctor
            if ctor is None:
                errors.append(f"{eid}: leaf/unsupported entry must set non-null 'constructor'")
            else:
                if entry.get("status") == "explicitly_unsupported":
                    unsup_ledger_ctors[eid] = ctor
                if ctor not in basis_map:
                    errors.append(
                        f"{eid}: constructor '{ctor}' is missing from HarvardAUSection `def basis`"
                    )
                elif entry.get("basis") != basis_map[ctor]:
                    errors.append(
                        f"{eid}: basis mismatch — ledger has '{entry.get('basis')}', "
                        f"HarvardAUSection.basis has '{basis_map[ctor]}'"
                    )
        elif ctor is not None:
            errors.append(f"{eid}: rule entry must not set 'constructor' ({ctor})")

    check_ctor_and_unsup_parity(
        ctor_entries, unsup_ledger_ctors, code_map, unsup_set, "HarvardAUSection", errors
    )

    status_counts = Counter(
        e.get("status") for e in entries if isinstance(e, dict) and isinstance(e.get("status"), str)
    )
    impl_leaves = [
        e for e in entries
        if isinstance(e, dict) and e.get("status") == "implemented" and e.get("kind") == "leaf"
    ]
    empty_impl_leaves = sorted(e["id"] for e in impl_leaves if not entry_has_golden_vectors(e))
    planned_ids = sorted(
        e["id"] for e in entries if isinstance(e, dict) and e.get("status") == "planned"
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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument(
        "--strict-freeze",
        action="store_true",
        help="Fail on planned or unproved implemented leaves.",
    )
    args = parser.parse_args(argv)
    errors, stats = validate_traceability(args.root.resolve(), strict_freeze=args.strict_freeze)
    if errors:
        mode = " --strict-freeze" if args.strict_freeze else ""
        print(f"check_harvard_au_traceability{mode}: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            "Fix: align contracts/harvard-au-traceability.json with CampCite/HarvardAU/Section.lean, "
            "Proofs/*.lean, and Tests/HarvardAUGoldenVectors.json."
        )
        return 1
    print(
        f"check_harvard_au_traceability: PASS ({stats['total']} entries; "
        f"{stats['frozen_ctors']} frozen HarvardAUSection ctors [{stats['implemented_leaves']} implemented leaves, "
        f"{stats['explicitly_unsupported']} explicitly_unsupported], {stats['planned']} planned)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
