#!/usr/bin/env python3
"""Gate 9: Verify internal parity of contracts/ctr13-traceability.json with CTRSection and proofs."""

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
    entry_has_golden_vectors,
    norm_ws,
    parse_section_files,
)

ROOT = Path(__file__).resolve().parent.parent
LEDGER_REL = Path("contracts") / "ctr13-traceability.json"
CTR13_DIR = Path("CampCite") / "CTR13"
SECTION_FILES = ("SectionGroups.lean", "SectionCode.lean", "SectionParse.lean", "Section.lean")
ALLOWED_GOLDEN_FILES = ("Tests/CoreGoldenVectors.json", "Tests/CTR13LeafVectors.json")
EXPECTED_STYLE = "harvard_ctr"

VALID_SECTIONS = {"E", "F", "G"}
VALID_KINDS = {"group", "subheading", "leaf", "rule"}
VALID_STATUSES = {
    "implemented", "planned", "candidate_unsupported", "contextual", "explicitly_unsupported",
}
VALID_TITLE_CASING = {"not_applicable", "sentence", "title_case"}
VALID_PLACE_RULE = {"jurisdiction_if_multi", "not_applicable", "omit", "significant_only", "venue_required"}
VALID_DOI_URL_RULE = {
    "doi_no_accessed", "doi_no_accessed_or_url_accessed", "doi_or_url_with_accessed",
    "email_list", "mixed", "none", "platform_or_service_accessed", "url_with_accessed", "viewed_date",
}
REQUIRED_GROUPS = {"E", "F"} | {f"G{i:02d}" for i in range(1, 34)}
REQUIRED_SECTIONS_COVERED = {"E", "F", "G1-G33"}
REQUIRED_TOP_KEYS = (
    "schemaVersion", "handbook", "sectionsCovered", "pdfPageRange",
    "handbookPageRange", "copyrightNotice", "stage2Notes", "entries",
)


def _check_entry_fields(
    entry: dict[str, object], idx: int, seen_ids: set[str], seen_ctors: dict[str, str], errors: list[str]
) -> None:
    eid = check_common_entry_fields(entry, idx, LEDGER_REL, seen_ids, seen_ctors, errors)
    if eid is None:
        return
    for field, allowed in (
        ("section", VALID_SECTIONS), ("kind", VALID_KINDS), ("status", VALID_STATUSES),
        ("titleCasing", VALID_TITLE_CASING), ("placeRule", VALID_PLACE_RULE), ("doiUrlRule", VALID_DOI_URL_RULE),
    ):
        val = entry.get(field)
        if not isinstance(val, str) or val not in allowed:
            errors.append(f"{eid}: invalid {field} {val!r}; allowed={sorted(allowed)}")
    pdf_pages = entry.get("pdfPages")
    if (
        not isinstance(pdf_pages, list) or not pdf_pages
        or any(type(p) is not int or p <= 0 for p in pdf_pages)
        or any(pdf_pages[i] >= pdf_pages[i + 1] for i in range(len(pdf_pages) - 1))
    ):
        errors.append(
            f"{eid}: 'pdfPages' must be a non-empty strictly ascending list of positive ints (got {pdf_pages!r})"
        )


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
    entries = ledger.get("entries")
    if not isinstance(entries, list) or not entries:
        return errors + [f"{LEDGER_REL.as_posix()}: 'entries' must be a non-empty list"], {}

    raw_covered = ledger.get("sectionsCovered")
    if not isinstance(raw_covered, list) or any(not isinstance(s, str) for s in raw_covered):
        errors.append(f"{LEDGER_REL.as_posix()}: 'sectionsCovered' must be a list of strings")
    else:
        missing_cov = sorted(REQUIRED_SECTIONS_COVERED - set(raw_covered))
        if missing_cov:
            errors.append(f"{LEDGER_REL.as_posix()}: sectionsCovered missing {missing_cov}")

    seen_ids: set[str] = set()
    seen_ctors: dict[str, str] = {}
    groups_present: set[str] = set()
    proof_cache: dict[str, str] = {}
    golden_cache: GoldenCache = {}
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"entry[{idx}]: must be a JSON object")
            continue
        _check_entry_fields(entry, idx, seen_ids, seen_ctors, errors)
        if isinstance(entry.get("group"), str):
            groups_present.add(entry["group"])

    missing_groups = sorted(REQUIRED_GROUPS - groups_present)
    if missing_groups:
        errors.append(f"missing required group(s) in ledger: {', '.join(missing_groups)}")

    check_cross_refs(entries, seen_ids, errors)
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        req_golden = entry.get("status") == "implemented" and entry.get("kind") == "leaf"
        check_entry_proofs(
            root,
            entry,
            req_golden,
            "Section G leaf",
            proof_cache,
            errors,
            golden_cache=golden_cache,
            allowed_golden_files=ALLOWED_GOLDEN_FILES,
            expected_style=EXPECTED_STYLE,
        )

    code_map, _parse_map, unsup_set, sec_errors = parse_section_files(root, CTR13_DIR, SECTION_FILES, "CTRSection")
    errors.extend(sec_errors)

    ctor_g_entries: dict[str, str | None] = {}
    unsup_ledger_ctors: dict[str, str] = {}
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str) or entry.get("section") != "G":
            continue
        eid = entry["id"]
        ctor = norm_ws(entry["constructor"]) if isinstance(entry.get("constructor"), str) else None
        needs_ctor = entry.get("kind") == "leaf" or entry.get("status") == "explicitly_unsupported"
        if needs_ctor:
            ctor_g_entries[eid] = ctor
            if ctor is None:
                errors.append(f"{eid}: Section G leaf/unsupported entry must set non-null 'constructor'")
            elif entry.get("status") == "explicitly_unsupported":
                unsup_ledger_ctors[eid] = ctor
        elif ctor is not None:
            errors.append(f"{eid}: non-leaf contextual/group Section G entry must not set 'constructor' ({ctor})")

    check_ctor_and_unsup_parity(ctor_g_entries, unsup_ledger_ctors, code_map, unsup_set, "CTRSection", errors)

    status_counts = Counter(e.get("status") for e in entries if isinstance(e, dict) and isinstance(e.get("status"), str))
    sec_counts = Counter(e.get("section") for e in entries if isinstance(e, dict) and isinstance(e.get("section"), str))
    impl_g_leaves = [
        e for e in entries
        if isinstance(e, dict) and e.get("section") == "G" and e.get("status") == "implemented" and e.get("kind") == "leaf"
    ]
    empty_impl_g_leaves = sorted(e["id"] for e in impl_g_leaves if not entry_has_golden_vectors(e))
    planned_ids = sorted(e["id"] for e in entries if isinstance(e, dict) and e.get("status") == "planned")
    cand_ids = sorted(e["id"] for e in entries if isinstance(e, dict) and e.get("status") == "candidate_unsupported")

    if strict_freeze:
        if planned_ids:
            errors.append(
                f"--strict-freeze: {len(planned_ids)} planned entries remain "
                f"(sample: {', '.join(planned_ids[:10])}{'...' if len(planned_ids) > 10 else ''})"
            )
        if cand_ids:
            errors.append(f"--strict-freeze: {len(cand_ids)} candidate_unsupported entries remain")
        if empty_impl_g_leaves:
            errors.append(
                f"--strict-freeze: {len(empty_impl_g_leaves)} implemented Section G leaf entries "
                f"lack goldenFile/goldenVectors ({', '.join(empty_impl_g_leaves)})"
            )

    stats: dict[str, object] = {
        "total": len(entries), "ef": sec_counts["E"] + sec_counts["F"], "g": sec_counts["G"],
        "implemented": status_counts["implemented"], "implemented_g_leaves": len(impl_g_leaves),
        "frozen_ctors": len(ctor_g_entries), "planned": status_counts["planned"],
        "candidate_unsupported": status_counts["candidate_unsupported"],
        "contextual": status_counts["contextual"], "explicitly_unsupported": status_counts["explicitly_unsupported"],
        "empty_proof_g_leaves": empty_impl_g_leaves,
    }
    return errors, stats


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument(
        "--strict-freeze", action="store_true",
        help="Fail on planned entries, candidate_unsupported entries, or implemented Section G leaves that lack goldenFile/goldenVectors.",
    )
    args = parser.parse_args(argv)
    errors, stats = validate_traceability(args.root.resolve(), strict_freeze=args.strict_freeze)
    if errors:
        mode = " --strict-freeze" if args.strict_freeze else ""
        print(f"check_traceability{mode}: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print("Fix: align contracts/ctr13-traceability.json with CampCite/CTR13/Section*.lean, Proofs/*.lean, and Tests/*.json.")
        return 1
    empty_leaves = stats["empty_proof_g_leaves"]
    empty_note = f"; {len(empty_leaves)} leaf proof gap(s): {', '.join(empty_leaves)}" if isinstance(empty_leaves, list) and empty_leaves else ""
    print(
        f"check_traceability: PASS ({stats['total']} entries: {stats['ef']} E/F, {stats['g']} G; "
        f"{stats['frozen_ctors']} frozen CTRSection ctors [{stats['implemented_g_leaves']} implemented G leaves, "
        f"{stats['explicitly_unsupported']} explicitly_unsupported], {stats['planned']} planned, "
        f"{stats['candidate_unsupported']} candidate_unsupported, {stats['contextual']} contextual{empty_note})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
