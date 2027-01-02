#!/usr/bin/env python3
"""Gate 8b: Verify Tests/CoreGoldenVectors.json against camp-cite-cli."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from notes_checks import (  # noqa: E402
    check_golden_plan_notes,
    validate_expected_notes_shape,
    validate_expected_superscripts_field,
)

ROOT = SCRIPTS_DIR.parent
VECTORS_REL = Path("Tests") / "CoreGoldenVectors.json"
VALID_VERDICTS = {"ready", "needs_input", "refused"}
VALID_STYLES = {"plain", "italic", "bold", "superscript", "small_caps"}


def run_cli(cli_bin: Path, raw_input: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(cli_bin)],
        input=raw_input,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def _validate_expected_entries(
    items: object, label: str, id_key: str, vec_name: str, errors: list[str]
) -> None:
    if not isinstance(items, list):
        errors.append(f"vector '{vec_name}': '{label}' must be a list")
        return
    for i, item in enumerate(items):
        if not isinstance(item, dict):
            errors.append(f"vector '{vec_name}': {label}[{i}] must be a JSON object")
            continue
        if not isinstance(item.get(id_key), str) or not item[id_key]:
            errors.append(f"vector '{vec_name}': {label}[{i}] missing non-empty '{id_key}'")
        if not isinstance(item.get("plain"), str):
            errors.append(f"vector '{vec_name}': {label}[{i}] missing string 'plain'")
        italics = item.get("expectedItalics")
        if not isinstance(italics, list) or any(not isinstance(s, str) for s in italics):
            errors.append(
                f"vector '{vec_name}': {label}[{i}] must provide string list 'expectedItalics'"
            )
        validate_expected_superscripts_field(item, f"vector '{vec_name}': {label}[{i}]", errors)


def _validate_vector_shape(vec: object, idx: int, seen_names: set[str]) -> list[str]:
    if not isinstance(vec, dict):
        return [f"vectors[{idx}]: must be a JSON object"]
    name = vec.get("name")
    if not isinstance(name, str) or not name.strip():
        return [f"vectors[{idx}]: missing non-empty string 'name'"]
    errors: list[str] = []
    if name in seen_names:
        errors.append(f"duplicate vector name '{name}'")
    seen_names.add(name)
    cat = vec.get("category")
    if not isinstance(cat, str) or not cat.strip():
        errors.append(f"vector '{name}': missing non-empty string 'category'")
    if not isinstance(vec.get("input"), dict):
        errors.append(f"vector '{name}': 'input' must be a JSON object")
    verdict = vec.get("expectedVerdict")
    if not isinstance(verdict, str) or verdict not in VALID_VERDICTS:
        errors.append(
            f"vector '{name}': invalid 'expectedVerdict' {verdict!r} "
            f"(expected one of {sorted(VALID_VERDICTS)})"
        )
    _validate_expected_entries(vec.get("expectedClusters"), "expectedClusters", "id", name, errors)
    _validate_expected_entries(
        vec.get("expectedBibliography"), "expectedBibliography", "recordId", name, errors
    )
    if "expectedNotes" in vec:
        validate_expected_notes_shape(vec.get("expectedNotes"), name, errors, require_italics=True)
    diag_codes = vec.get("expectedDiagnosticCodes")
    if not isinstance(diag_codes, list) or any(not isinstance(c, str) for c in diag_codes):
        errors.append(f"vector '{name}': 'expectedDiagnosticCodes' must be a list of strings")
    return errors


def _check_runs(
    context: str,
    actual: dict[str, object],
    expected_italics: list[str],
    errors: list[str],
    expected_superscripts: list[str] | None = None,
) -> None:
    runs = actual.get("runs")
    plain = actual.get("plain")
    if not isinstance(runs, list):
        errors.append(f"{context}: 'runs' must be a list")
        return
    parts: list[str] = []
    actual_italics: list[str] = []
    actual_superscripts: list[str] = []
    for i, run in enumerate(runs):
        if not isinstance(run, dict):
            errors.append(f"{context}: runs[{i}] must be an object")
            return
        style = run.get("style")
        text = run.get("text")
        if not isinstance(style, str) or style not in VALID_STYLES:
            errors.append(f"{context}: runs[{i}] has invalid style {style!r}")
            return
        if not isinstance(text, str):
            errors.append(f"{context}: runs[{i}] has non-string text")
            return
        parts.append(text)
        if style == "italic":
            actual_italics.append(text)
        elif style == "superscript":
            actual_superscripts.append(text)
    joined = "".join(parts)
    if joined != plain:
        errors.append(
            f"{context}: runs concatenation mismatch\n  plain: {plain!r}\n  runs:  {joined!r}"
        )
    if actual_italics != expected_italics:
        errors.append(
            f"{context}: italic runs mismatch\n  expected: {expected_italics!r}\n  actual:   {actual_italics!r}"
        )
    if expected_superscripts is not None and actual_superscripts != expected_superscripts:
        errors.append(
            f"{context}: superscript runs mismatch\n  expected: {expected_superscripts!r}\n  actual:   {actual_superscripts!r}"
        )


def _check_entries(
    vec_name: str,
    label: str,
    id_key: str,
    actual_list: object,
    expected_list: list[dict[str, object]],
    errors: list[str],
) -> None:
    if not isinstance(actual_list, list):
        errors.append(f"vector '{vec_name}': CLI output '{label}' must be a list")
        return
    actual_ids = [item.get(id_key) if isinstance(item, dict) else None for item in actual_list]
    expected_ids = [item[id_key] for item in expected_list]
    if actual_ids != expected_ids:
        errors.append(
            f"vector '{vec_name}': {label} order/IDs mismatch\n  expected: {expected_ids!r}\n  actual:   {actual_ids!r}"
        )
        return
    for actual, exp in zip(actual_list, expected_list):
        if not isinstance(actual, dict):
            errors.append(f"vector '{vec_name}': {label} entry must be an object")
            continue
        eid = str(exp[id_key])
        ctx = f"vector '{vec_name}' {label}[{eid}]"
        if actual.get("plain") != exp["plain"]:
            errors.append(
                f"{ctx}: plain text mismatch\n  expected: {exp['plain']!r}\n  actual:   {actual.get('plain')!r}"
            )
        raw_sups = exp.get("expectedSuperscripts")
        exp_sups = list(raw_sups) if isinstance(raw_sups, list) else None
        _check_runs(ctx, actual, list(exp["expectedItalics"]), errors, exp_sups)


def validate_vectors(
    root: Path,
    cli_bin: Path | None = None,
    vectors_rel: Path = VECTORS_REL,
) -> tuple[list[str], int, int]:
    vec_path = vectors_rel if vectors_rel.is_absolute() else (root / vectors_rel)
    label_rel = vectors_rel.as_posix()
    if not vec_path.is_file():
        return [f"{label_rel} is missing"], 0, 0
    try:
        payload = json.loads(vec_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"{label_rel} is invalid JSON: {exc}"], 0, 0

    if not isinstance(payload, dict):
        return [f"{label_rel} top-level value must be a JSON object"], 0, 0
    if payload.get("schemaVersion") != 1:
        return [f"{label_rel}: 'schemaVersion' must equal 1"], 0, 0
    vectors = payload.get("vectors")
    if not isinstance(vectors, list) or not vectors:
        return [f"{label_rel}: 'vectors' must be a non-empty list"], 0, 0

    shape_errors: list[str] = []
    seen_names: set[str] = set()
    categories: set[str] = set()
    for idx, vec in enumerate(vectors):
        shape_errors.extend(_validate_vector_shape(vec, idx, seen_names))
        if isinstance(vec, dict) and isinstance(vec.get("category"), str) and vec["category"].strip():
            categories.add(vec["category"])
    if shape_errors:
        return shape_errors, len(vectors), len(categories)

    if cli_bin is None:
        cli_bin = root / ".lake" / "build" / "bin" / "camp-cite-cli"
    if not cli_bin.exists():
        return [f"CLI binary not found at {cli_bin}; run 'lake build' first"], 0, 0

    errors: list[str] = []
    for vec in vectors:
        name = vec["name"]
        raw = json.dumps(vec["input"], ensure_ascii=False)
        proc = run_cli(cli_bin, raw)
        if proc.returncode != 0:
            errors.append(f"vector '{name}': CLI exited with {proc.returncode}: {proc.stderr.strip()}")
            continue
        try:
            plan = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            errors.append(f"vector '{name}': CLI returned invalid JSON: {exc}")
            continue
        if not isinstance(plan, dict):
            errors.append(f"vector '{name}': CLI output must be a JSON object")
            continue
        if plan.get("verdict") != vec["expectedVerdict"]:
            errors.append(
                f"vector '{name}': verdict mismatch expected '{vec['expectedVerdict']}', got '{plan.get('verdict')}'"
            )
        _check_entries(
            name, "renderedClusters", "id", plan.get("renderedClusters"), vec["expectedClusters"], errors
        )
        _check_entries(
            name, "bibliography", "recordId", plan.get("bibliography"), vec["expectedBibliography"], errors
        )
        check_golden_plan_notes(name, plan, vec.get("expectedNotes"), errors, _check_runs)
        diags = plan.get("diagnostics")
        if not isinstance(diags, list) or any(not isinstance(d, dict) or not isinstance(d.get("code"), str) for d in diags):
            errors.append(f"vector '{name}': CLI output 'diagnostics' must be a list of objects with string 'code'")
        else:
            actual_codes = [d["code"] for d in diags]
            if actual_codes != vec["expectedDiagnosticCodes"]:
                errors.append(
                    f"vector '{name}': diagnostics mismatch expected {vec['expectedDiagnosticCodes']!r}, got {actual_codes!r}"
                )

    return errors, len(vectors), len(categories)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--cli", type=Path, default=None)
    parser.add_argument("--vectors", type=Path, default=VECTORS_REL)
    args = parser.parse_args(argv)
    errors, n_vectors, n_categories = validate_vectors(
        args.root.resolve(), args.cli, args.vectors
    )
    vec_label = args.vectors.as_posix()
    if errors:
        print(f"check_core_golden_vectors ({vec_label}): FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            f"Fix: inspect failing vector(s) in {vec_label} or rebuild with "
            f"'lake build', then re-run python3 scripts/check_core_golden_vectors.py --vectors {vec_label}."
        )
        return 1
    print(
        f"check_core_golden_vectors ({vec_label}): PASS ({n_vectors} golden vectors across {n_categories} categories)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
