#!/usr/bin/env python3
"""Gate 9b: Verify parity of contracts/apa7-traceability.json with APASection and proofs."""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER_REL = Path("contracts") / "apa7-traceability.json"
APA7_DIR = Path("CampCite") / "APA7"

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

CODE_ARM_RE = re.compile(r'^\s*\|\s*(.+?)\s*=>\s*"([^"]+)"\s*$')
PARSE_ARM_RE = re.compile(r'^\s*\|\s*"([^"]+)"\s*=>\s*some\s*\((.+?)\)\s*$')
PARSE_SIMPLE_ARM_RE = re.compile(r'^\s*\|\s*"([^"]+)"\s*=>\s*some\s+(\.[A-Za-z0-9_]+)\s*$')
UNSUP_ARM_RE = re.compile(r"^\s*\|\s*(.+?)\s*=>\s*true\s*$")
CODE_FALLBACK_RE = re.compile(r"^\|\s*\.explicitlyUnsupported\s+\w+\s*=>\s*\w+\.val\s*$")
PARSE_FALLBACK_RE = re.compile(r"^\|\s*_\s*=>\s*none\s*$")
UNSUP_FALLBACK_RE = re.compile(r"^\|\s*(?:\.explicitlyUnsupported\s+_\s*=>\s*true|_\s*=>\s*false)\s*$")
DEF_BOUNDARY_RE = re.compile(r"^(?:def|theorem|example|inductive|structure|end|namespace)\b")


def _norm_ws(value: str) -> str:
    return " ".join(value.split())


def _scan_section_file(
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
                    ctor, sec_id = _norm_ws(m.group(1)), m.group(2)
                    if sec_id in code_map:
                        errors.append(f"{label} line {lineno}: duplicate code string '{sec_id}' in def code")
                    code_map[sec_id] = ctor
                elif not CODE_FALLBACK_RE.match(stripped):
                    errors.append(f"{label} line {lineno}: unrecognized arm in `def code`: {stripped}")
            elif mode == "parse":
                m = PARSE_ARM_RE.match(line) or PARSE_SIMPLE_ARM_RE.match(line)
                if m:
                    sec_id, ctor = m.group(1), _norm_ws(m.group(2))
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
                        ctor = _norm_ws(raw_ctor)
                        if ctor in unsup_set:
                            errors.append(f"{label} line {lineno}: duplicate constructor '{ctor}' in def isUnsupported")
                        unsup_set.add(ctor)
                else:
                    errors.append(f"{label} line {lineno}: unrecognized arm in `def isUnsupported`: {stripped}")
        elif mode in ("code", "parse", "unsup") and stripped and not stripped.startswith(("match ", "--")):
            errors.append(f"{label} line {lineno}: unexpected syntax in `def {mode}`: {stripped}")


def _parse_section_files(root: Path) -> tuple[dict[str, str], dict[str, str], set[str], list[str]]:
    errors: list[str] = []
    code_map: dict[str, str] = {}
    parse_map: dict[str, str] = {}
    unsup_set: set[str] = set()
    apa_dir = root / APA7_DIR
    candidates = [apa_dir / n for n in ("Section.lean", "SectionCode.lean", "SectionParse.lean")]
    existing = [p for p in candidates if p.is_file()]
    if not existing:
        return {}, {}, set(), [f"{(APA7_DIR / 'Section.lean').as_posix()} is missing"]
    for path in existing:
        _scan_section_file(path, code_map, parse_map, unsup_set, errors)
    if not code_map:
        errors.append("APASection: could not find any string arms in `def code`")
    if not parse_map:
        errors.append("APASection: could not find any string arms in `def parse`")
    for sec_id, ctor in sorted(code_map.items()):
        if sec_id not in parse_map:
            errors.append(f"APASection: '{sec_id}' ({ctor}) is in `def code` but missing from `def parse`")
        elif parse_map[sec_id] != ctor:
            errors.append(
                f"APASection: '{sec_id}' constructor mismatch between `def code` ({ctor}) and `def parse` ({parse_map[sec_id]})"
            )
    for sec_id, ctor in sorted(parse_map.items()):
        if sec_id not in code_map:
            errors.append(f"APASection: '{sec_id}' ({ctor}) is in `def parse` but missing from `def code`")
    return code_map, parse_map, unsup_set, errors


def _decl_exists(text: str, name: str) -> bool:
    return bool(re.search(rf"(?m)^(?:private\s+)?(?:theorem|example)\s+{re.escape(name)}\b", text))


def _check_entry_fields(
    entry: dict[str, object],
    idx: int,
    seen_ids: set[str],
    seen_ctors: dict[str, str],
    errors: list[str],
) -> None:
    eid = entry.get("id")
    if not isinstance(eid, str) or not eid.strip():
        errors.append(f"entry[{idx}]: missing or empty 'id'")
        return
    if eid in seen_ids:
        errors.append(f"duplicate id '{eid}' in contracts/apa7-traceability.json")
    seen_ids.add(eid)
    title = entry.get("title")
    if not isinstance(title, str) or not title.strip():
        errors.append(f"{eid}: 'title' must be a non-empty string")
    for field, allowed in (
        ("chapter", VALID_CHAPTERS),
        ("kind", VALID_KINDS),
        ("status", VALID_STATUSES),
    ):
        val = entry.get(field)
        if not isinstance(val, str) or val not in allowed:
            errors.append(f"{eid}: invalid {field} {val!r}; allowed={sorted(allowed)}")
    for opt_field in ("ctrSectionH", "ctrDivergence"):
        val = entry.get(opt_field)
        if val is not None and (not isinstance(val, str) or not val.strip()):
            errors.append(f"{eid}: '{opt_field}' must be null or a non-empty string")
    ctor = entry.get("constructor")
    if ctor is not None:
        if not isinstance(ctor, str) or not ctor.strip():
            errors.append(f"{eid}: 'constructor' must be null or a non-empty string")
        else:
            norm = _norm_ws(ctor)
            if norm in seen_ctors:
                errors.append(f"duplicate constructor '{norm}' used by '{seen_ctors[norm]}' and '{eid}'")
            seen_ctors[norm] = eid
    cross_refs = entry.get("crossRefs")
    if not isinstance(cross_refs, list) or any(not isinstance(r, str) for r in cross_refs):
        errors.append(f"{eid}: 'crossRefs' must be a list of entry ID strings")
    proof_names = entry.get("proofNames")
    if not isinstance(proof_names, list) or any(not isinstance(n, str) or not n.strip() for n in proof_names):
        errors.append(f"{eid}: 'proofNames' must be a list of non-empty declaration names")


def _check_proofs(
    root: Path, entry: dict[str, object], file_cache: dict[str, str], errors: list[str]
) -> None:
    eid, status, kind = str(entry["id"]), entry.get("status"), entry.get("kind")
    module, proof_module, raw_names = entry.get("module"), entry.get("proofModule"), entry.get("proofNames")
    proof_names = [n for n in raw_names if isinstance(n, str) and n.strip()] if isinstance(raw_names, list) else []
    if status == "implemented" and isinstance(module, str) and module and not (root / module).is_file():
        errors.append(f"{eid}: implemented module '{module}' does not exist")
    if status == "implemented" and kind == "leaf":
        if not isinstance(proof_module, str) or not proof_module:
            errors.append(f"{eid}: implemented leaf must specify 'proofModule'")
            return
    if not proof_names:
        return
    if not isinstance(proof_module, str) or not proof_module:
        errors.append(f"{eid}: lists proofNames {proof_names} without a 'proofModule'")
        return
    proof_path = root / proof_module
    if not proof_path.is_file():
        errors.append(f"{eid}: proofModule '{proof_module}' does not exist")
        return
    if proof_module not in file_cache:
        file_cache[proof_module] = proof_path.read_text(encoding="utf-8")
    for name in proof_names:
        if not _decl_exists(file_cache[proof_module], name):
            errors.append(f"{eid}: proof declaration '{name}' not found in '{proof_module}'")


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

    divs = ledger.get("ctrDivergences")
    if not isinstance(divs, list) or len(divs) < 5:
        errors.append(f"{LEDGER_REL.as_posix()}: 'ctrDivergences' must document all 5 CTR Section H overrides")

    seen_ids: set[str] = set()
    seen_ctors: dict[str, str] = {}
    chapters_present: set[str] = set()
    proof_cache: dict[str, str] = {}
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"entry[{idx}]: must be a JSON object")
            continue
        _check_entry_fields(entry, idx, seen_ids, seen_ctors, errors)
        if isinstance(entry.get("chapter"), str):
            chapters_present.add(entry["chapter"])

    missing_chapters = sorted(REQUIRED_CHAPTERS - chapters_present)
    if missing_chapters:
        errors.append(f"missing required chapter(s) in ledger: {', '.join(missing_chapters)}")

    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        refs = entry.get("crossRefs")
        if isinstance(refs, list):
            for ref in refs:
                if isinstance(ref, str) and ref not in seen_ids:
                    errors.append(f"{entry['id']}: crossRef target '{ref}' does not exist in ledger")
        _check_proofs(root, entry, proof_cache, errors)

    code_map, _parse_map, unsup_set, sec_errors = _parse_section_files(root)
    errors.extend(sec_errors)

    ctor_entries: dict[str, str | None] = {}
    unsup_ledger_ctors: dict[str, str] = {}
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            continue
        eid = entry["id"]
        ctor = _norm_ws(entry["constructor"]) if isinstance(entry.get("constructor"), str) else None
        needs_ctor = entry.get("kind") == "leaf" or entry.get("status") == "explicitly_unsupported"
        if needs_ctor:
            ctor_entries[eid] = ctor
            if ctor is None:
                errors.append(f"{eid}: leaf/unsupported entry must set non-null 'constructor'")
            elif entry.get("status") == "explicitly_unsupported":
                unsup_ledger_ctors[eid] = ctor
        elif ctor is not None:
            errors.append(f"{eid}: rule entry must not set 'constructor' ({ctor})")

    for eid, ctor in sorted(ctor_entries.items()):
        if eid not in code_map:
            errors.append(f"{eid}: present in ledger but missing from APASection `def code`")
        elif ctor is not None and code_map[eid] != ctor:
            errors.append(f"{eid}: constructor mismatch — ledger has '{ctor}', APASection has '{code_map[eid]}'")
    for sec_id, ctor in sorted(code_map.items()):
        if sec_id not in ctor_entries:
            errors.append(f"{sec_id}: constructor '{ctor}' exists in APASection but is not a leaf/unsupported entry in ledger")

    for eid, ctor in sorted(unsup_ledger_ctors.items()):
        if ctor not in unsup_set:
            errors.append(f"{eid}: explicitly_unsupported constructor '{ctor}' missing from APASection `def isUnsupported`")
    ledger_unsup_vals = set(unsup_ledger_ctors.values())
    for ctor in sorted(unsup_set):
        if ctor not in ledger_unsup_vals:
            errors.append(f"APASection `def isUnsupported` marks '{ctor}' unsupported, but ledger does not")

    status_counts = Counter(e.get("status") for e in entries if isinstance(e, dict) and isinstance(e.get("status"), str))
    impl_leaves = [e for e in entries if isinstance(e, dict) and e.get("status") == "implemented" and e.get("kind") == "leaf"]
    empty_impl_leaves = sorted(e["id"] for e in impl_leaves if not e.get("proofNames"))
    planned_ids = sorted(e["id"] for e in entries if isinstance(e, dict) and e.get("status") == "planned")

    if strict_freeze:
        if planned_ids:
            errors.append(f"--strict-freeze: {len(planned_ids)} planned entries remain ({', '.join(planned_ids[:10])})")
        if empty_impl_leaves:
            errors.append(f"--strict-freeze: {len(empty_impl_leaves)} implemented leaf entries have empty proofNames ({', '.join(empty_impl_leaves)})")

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
        print("Fix: align contracts/apa7-traceability.json with CampCite/APA7/Section*.lean and CampCite/APA7/Proofs/*.lean.")
        return 1
    print(
        f"check_apa7_traceability: PASS ({stats['total']} entries; "
        f"{stats['frozen_ctors']} frozen APASection ctors [{stats['implemented_leaves']} implemented leaves, "
        f"{stats['explicitly_unsupported']} explicitly_unsupported], {stats['planned']} planned)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
