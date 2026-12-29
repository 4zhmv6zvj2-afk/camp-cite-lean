#!/usr/bin/env python3
"""Gate 9b: Verify parity of contracts/apa7-traceability.json with APASection and proofs."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from traceability_common import (
    GoldenCache,
    check_common_entry_fields,
    check_cross_refs,
    check_ctor_and_unsup_parity,
    check_entry_proofs,
    entry_has_verification,
    norm_ws,
    parse_section_files,
)

ROOT = Path(__file__).resolve().parent.parent
LEDGER_REL = Path("contracts") / "apa7-traceability.json"
APA7_DIR = Path("CampCite") / "APA7"
SECTION_FILES = ("Section.lean", "SectionCode.lean", "SectionParse.lean")
ALLOWED_GOLDEN_FILES = ("Tests/APAGoldenVectors.json",)
EXPECTED_STYLE = "apa7"

VALID_CHAPTERS = {"Ch08", "Ch09", "Ch10", "Ch11"}
VALID_KINDS = {"rule", "leaf"}
VALID_STATUSES = {"implemented", "planned", "explicitly_unsupported"}
REQUIRED_CHAPTERS = {"Ch08", "Ch09", "Ch10", "Ch11"}
REQUIRED_TOP_KEYS = (
    "schemaVersion",
    "handbook",
    "chaptersCovered",
    "copyrightNotice",
    "ctrDivergences",
    "entries",
)


def _extract_divergence_ids(raw_divs: object, errors: list[str]) -> set[str]:
    if not isinstance(raw_divs, list) or len(raw_divs) < 5:
        errors.append(f"{LEDGER_REL.as_posix()}: 'ctrDivergences' must document all 5 CTR Section H overrides")
        return set()
    ids: set[str] = set()
    for i, item in enumerate(raw_divs):
        if isinstance(item, dict):
            did = item.get("id")
            if isinstance(did, str) and did.strip():
                ids.add(did.strip())
            else:
                errors.append(f"{LEDGER_REL.as_posix()}: ctrDivergences[{i}] missing non-empty string 'id'")
        elif isinstance(item, str) and item.strip():
            ids.add(item.strip())
        else:
            errors.append(f"{LEDGER_REL.as_posix()}: ctrDivergences[{i}] must be a divergence object or ID string")
    return ids


def _check_entry_fields(
    entry: dict[str, object],
    idx: int,
    seen_ids: set[str],
    seen_ctors: dict[str, str],
    valid_div_ids: set[str],
    errors: list[str],
) -> None:
    eid = check_common_entry_fields(entry, idx, LEDGER_REL, seen_ids, seen_ctors, errors)
    if eid is None:
        return
    for field, allowed in (
        ("chapter", VALID_CHAPTERS),
        ("kind", VALID_KINDS),
        ("status", VALID_STATUSES),
    ):
        val = entry.get(field)
        if not isinstance(val, str) or val not in allowed:
            errors.append(f"{eid}: invalid {field} {val!r}; allowed={sorted(allowed)}")
    sec_h = entry.get("ctrSectionH")
    if sec_h is not None and (not isinstance(sec_h, str) or not sec_h.strip()):
        errors.append(f"{eid}: 'ctrSectionH' must be null or a non-empty string")
    div = entry.get("ctrDivergence")
    if div is not None:
        if not isinstance(div, str) or not div.strip():
            errors.append(f"{eid}: 'ctrDivergence' must be null or a non-empty string")
        elif valid_div_ids and div not in valid_div_ids:
            errors.append(f"{eid}: unknown ctrDivergence '{div}' not in top-level ctrDivergences {sorted(valid_div_ids)}")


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

    raw_covered = ledger.get("chaptersCovered")
    if not isinstance(raw_covered, list) or any(not isinstance(s, str) for s in raw_covered):
        errors.append(f"{LEDGER_REL.as_posix()}: 'chaptersCovered' must be a list of strings")
    else:
        missing_cov = sorted(REQUIRED_CHAPTERS - set(raw_covered))
        if missing_cov:
            errors.append(f"{LEDGER_REL.as_posix()}: chaptersCovered missing {missing_cov}")

    valid_div_ids = _extract_divergence_ids(ledger.get("ctrDivergences"), errors)

    seen_ids: set[str] = set()
    seen_ctors: dict[str, str] = {}
    chapters_present: set[str] = set()
    proof_cache: dict[str, str] = {}
    golden_cache: GoldenCache = {}
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"entry[{idx}]: must be a JSON object")
            continue
        _check_entry_fields(entry, idx, seen_ids, seen_ctors, valid_div_ids, errors)
        if isinstance(entry.get("chapter"), str):
            chapters_present.add(entry["chapter"])

    missing_chapters = sorted(REQUIRED_CHAPTERS - chapters_present)
    if missing_chapters:
        errors.append(f"missing required chapter(s) in ledger: {', '.join(missing_chapters)}")

    check_cross_refs(entries, seen_ids, errors)
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        req_pm = entry.get("status") == "implemented" and entry.get("kind") == "leaf"
        check_entry_proofs(
            root,
            entry,
            req_pm,
            "leaf",
            proof_cache,
            errors,
            golden_cache=golden_cache,
            allowed_golden_files=ALLOWED_GOLDEN_FILES,
            expected_style=EXPECTED_STYLE,
        )

    code_map, _parse_map, unsup_set, sec_errors = parse_section_files(root, APA7_DIR, SECTION_FILES, "APASection")
    errors.extend(sec_errors)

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
            elif entry.get("status") == "explicitly_unsupported":
                unsup_ledger_ctors[eid] = ctor
        elif ctor is not None:
            errors.append(f"{eid}: rule entry must not set 'constructor' ({ctor})")

    check_ctor_and_unsup_parity(ctor_entries, unsup_ledger_ctors, code_map, unsup_set, "APASection", errors)

    status_counts = Counter(e.get("status") for e in entries if isinstance(e, dict) and isinstance(e.get("status"), str))
    impl_leaves = [e for e in entries if isinstance(e, dict) and e.get("status") == "implemented" and e.get("kind") == "leaf"]
    empty_impl_leaves = sorted(e["id"] for e in impl_leaves if not entry_has_verification(e))
    planned_ids = sorted(e["id"] for e in entries if isinstance(e, dict) and e.get("status") == "planned")

    if strict_freeze:
        if planned_ids:
            errors.append(f"--strict-freeze: {len(planned_ids)} planned entries remain ({', '.join(planned_ids[:10])})")
        if empty_impl_leaves:
            errors.append(
                f"--strict-freeze: {len(empty_impl_leaves)} implemented leaf entries "
                f"have neither proofNames nor goldenVectors ({', '.join(empty_impl_leaves)})"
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
    parser.add_argument("--strict-freeze", action="store_true", help="Fail on planned or unproved implemented leaves.")
    args = parser.parse_args(argv)
    errors, stats = validate_traceability(args.root.resolve(), strict_freeze=args.strict_freeze)
    if errors:
        mode = " --strict-freeze" if args.strict_freeze else ""
        print(f"check_apa7_traceability{mode}: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print("Fix: align contracts/apa7-traceability.json with CampCite/APA7/Section*.lean, Proofs/*.lean, and Tests/APAGoldenVectors.json.")
        return 1
    print(
        f"check_apa7_traceability: PASS ({stats['total']} entries; "
        f"{stats['frozen_ctors']} frozen APASection ctors [{stats['implemented_leaves']} implemented leaves, "
        f"{stats['explicitly_unsupported']} explicitly_unsupported], {stats['planned']} planned)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
