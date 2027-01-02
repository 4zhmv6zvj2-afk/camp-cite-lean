#!/usr/bin/env python3
"""Gate 8: Validate contracts/*-wire-schema.json (CTR13, APA7, HarvardAU, IEEE) and run golden CLI vectors."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from notes_checks import check_wire_plan_notes  # noqa: E402
import style_registry  # noqa: E402

ROOT = SCRIPTS_DIR.parent
SCHEMA_FILES: tuple[tuple[str, str], ...] = style_registry.WIRE_SCHEMA_FILES


def run_cli(cli_bin: Path, raw_input: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(cli_bin)],
        input=raw_input,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def validate_schema_file(
    root: Path, rel_schema: str, cli_bin: Path | None = None
) -> tuple[list[str], int, int]:
    schema_path = root / rel_schema
    if not schema_path.exists():
        return [f"{rel_schema} is missing"], 0, 0
    try:
        contract = json.loads(schema_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"{rel_schema} is invalid JSON: {exc}"], 0, 0

    errors: list[str] = []
    for req_key in ("schemaVersion", "bounds", "goldenValidVectors", "goldenRejectionVectors"):
        if req_key not in contract:
            errors.append(f"{rel_schema} missing key '{req_key}'")
    if errors:
        return errors, 0, 0

    if cli_bin is None:
        cli_bin = root / ".lake" / "build" / "bin" / "camp-cite-cli"
    if not cli_bin.exists():
        return [f"CLI binary not found at {cli_bin}; run 'lake build' first"], 0, 0

    valid_vectors = contract["goldenValidVectors"]
    reject_vectors = contract["goldenRejectionVectors"]

    for vec in valid_vectors:
        name = f"{rel_schema}:{vec['name']}"
        raw = json.dumps(vec["input"], ensure_ascii=False)
        proc = run_cli(cli_bin, raw)
        if proc.returncode != 0:
            errors.append(f"valid vector '{name}' exited with {proc.returncode}: {proc.stderr.strip()}")
            continue
        try:
            plan = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            errors.append(f"valid vector '{name}' returned invalid JSON: {exc}")
            continue
        if not isinstance(plan, dict):
            errors.append(f"valid vector '{name}': CLI output must be a JSON object")
            continue
        if plan.get("verdict") != vec["expectedVerdict"]:
            errors.append(
                f"valid vector '{name}': expected verdict '{vec['expectedVerdict']}', got '{plan.get('verdict')}'"
            )
        actual_clusters = {c["id"]: c["plain"] for c in plan.get("renderedClusters", [])}
        if actual_clusters != vec["expectedClusters"]:
            errors.append(
                f"valid vector '{name}': cluster mismatch\n  expected: {vec['expectedClusters']}\n  actual:   {actual_clusters}"
            )
        actual_bib = {e["recordId"]: e["plain"] for e in plan.get("bibliography", [])}
        if actual_bib != vec["expectedBibliography"]:
            errors.append(
                f"valid vector '{name}': bibliography mismatch\n  expected: {vec['expectedBibliography']}\n  actual:   {actual_bib}"
            )
        check_wire_plan_notes(name, plan, vec.get("expectedNotes"), errors)
        actual_codes = [d["code"] for d in plan.get("diagnostics", [])]
        if actual_codes != vec["expectedDiagnosticCodes"]:
            errors.append(
                f"valid vector '{name}': diagnostics mismatch expected {vec['expectedDiagnosticCodes']}, got {actual_codes}"
            )

    for vec in reject_vectors:
        name = f"{rel_schema}:{vec['name']}"
        proc = run_cli(cli_bin, vec["rawInput"])
        if proc.returncode == 0:
            errors.append(f"rejection vector '{name}' unexpectedly succeeded with stdout: {proc.stdout.strip()}")
            continue
        try:
            err_obj = json.loads(proc.stderr)
        except json.JSONDecodeError as exc:
            errors.append(f"rejection vector '{name}' stderr was not JSON: {exc} ({proc.stderr.strip()})")
            continue
        if err_obj.get("error") != vec["expectedError"]:
            errors.append(
                f"rejection vector '{name}': expected error '{vec['expectedError']}', got '{err_obj.get('error')}'"
            )

    return errors, len(valid_vectors), len(reject_vectors)


def validate_contract(root: Path, cli_bin: Path | None = None) -> tuple[list[str], int, int]:
    all_errors: list[str] = []
    total_valid = 0
    total_reject = 0
    for _, rel_schema in SCHEMA_FILES:
        errs, nv, nr = validate_schema_file(root, rel_schema, cli_bin)
        all_errors.extend(errs)
        total_valid += nv
        total_reject += nr
    return all_errors, total_valid, total_reject


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--cli", type=Path, default=None)
    args = parser.parse_args(argv)
    resolved_root = args.root.resolve()
    all_errors: list[str] = []
    parts: list[str] = []
    total_valid = 0
    total_reject = 0
    for label, rel_schema in SCHEMA_FILES:
        errs, nv, nr = validate_schema_file(resolved_root, rel_schema, args.cli)
        all_errors.extend(errs)
        total_valid += nv
        total_reject += nr
        parts.append(f"{label}: {nv} valid + {nr} reject")
    if all_errors:
        print(f"check_wire_contract: FAIL ({len(all_errors)} violation(s))")
        for err in all_errors:
            print(f"  - {err}")
        print(
            "Fix: align CampCite/Export/WireCodec*.lean, CampCite/Export/WireDispatch.lean, "
            "and contracts/*-wire-schema.json, rebuild with 'lake build', and re-run "
            "python3 scripts/check_wire_contract.py."
        )
        return 1
    detail = "; ".join(parts)
    print(
        f"check_wire_contract: PASS ({detail}; total {total_valid} valid golden vectors + "
        f"{total_reject} malformed-input rejection vectors)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
