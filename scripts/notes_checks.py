#!/usr/bin/env python3
"""Shared notes and superscript validation helpers across golden, wire-contract, and bank harnesses."""

from __future__ import annotations

from typing import Callable

RunsChecker = Callable[[str, dict[str, object], list[str], list[str], list[str] | None], None]
WIRE_NOTE_KEYS = frozenset({"number", "clusterId", "plain"})


def is_exact_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def extract_styled_runs(entry: object, style_name: str) -> list[object]:
    runs = entry.get("runs") if isinstance(entry, dict) else None
    if not isinstance(runs, list):
        return []
    return [r.get("text") for r in runs if isinstance(r, dict) and r.get("style") == style_name]


def validate_expected_superscripts_field(
    item: dict[str, object], ctx: str, errors: list[str]
) -> None:
    if "expectedSuperscripts" not in item:
        return
    sups = item.get("expectedSuperscripts")
    if not isinstance(sups, list) or any(not isinstance(s, str) for s in sups):
        errors.append(f"{ctx} must provide string list 'expectedSuperscripts'")


def validate_expected_notes_shape(
    items: object,
    vec_name: str,
    errors: list[str],
    *,
    require_italics: bool = True,
) -> None:
    if not isinstance(items, list):
        errors.append(f"vector '{vec_name}': 'expectedNotes' must be a list")
        return
    for i, item in enumerate(items):
        ctx = f"vector '{vec_name}': expectedNotes[{i}]"
        if not isinstance(item, dict):
            errors.append(f"{ctx} must be a JSON object")
            continue
        if not is_exact_int(item.get("number")):
            errors.append(f"{ctx} missing integer 'number'")
        if not isinstance(item.get("clusterId"), str) or not item["clusterId"]:
            errors.append(f"{ctx} missing non-empty 'clusterId'")
        if not isinstance(item.get("plain"), str):
            errors.append(f"{ctx} missing string 'plain'")
        if require_italics:
            italics = item.get("expectedItalics")
            if not isinstance(italics, list) or any(not isinstance(s, str) for s in italics):
                errors.append(f"{ctx} must provide string list 'expectedItalics'")
            validate_expected_superscripts_field(item, ctx, errors)
        else:
            extra = sorted(set(item) - WIRE_NOTE_KEYS)
            if extra:
                errors.append(f"{ctx} contains unsupported wire keys {extra!r}")


def _check_plan_notes_core(
    prefix: str,
    plan: dict[str, object],
    expected_notes: object,
    errors: list[str],
    check_runs_fn: RunsChecker | None = None,
) -> None:
    if not expected_notes:
        if "notes" in plan:
            errors.append(
                f"{prefix}: unexpected 'notes' key in plan when expectedNotes is omitted/empty"
            )
        return
    assert isinstance(expected_notes, list)
    actual_notes = plan.get("notes")
    if not isinstance(actual_notes, list):
        errors.append(f"{prefix}: CLI output 'notes' must be a list")
        return
    if len(actual_notes) != len(expected_notes):
        errors.append(
            f"{prefix}: notes count mismatch expected {len(expected_notes)}, got {len(actual_notes)}"
        )
        return
    for i, (actual, exp) in enumerate(zip(actual_notes, expected_notes)):
        ctx = f"{prefix} notes[{i}]"
        if not isinstance(actual, dict):
            errors.append(f"{ctx}: must be a JSON object")
            continue
        if not is_exact_int(actual.get("number")) or actual.get("number") != exp["number"]:
            errors.append(
                f"{ctx}: number mismatch expected {exp['number']!r}, got {actual.get('number')!r}"
            )
        if actual.get("clusterId") != exp["clusterId"]:
            errors.append(
                f"{ctx}: clusterId mismatch expected {exp['clusterId']!r}, got {actual.get('clusterId')!r}"
            )
        if actual.get("plain") != exp["plain"]:
            errors.append(
                f"{ctx}: plain text mismatch\n  expected: {exp['plain']!r}\n  actual:   {actual.get('plain')!r}"
            )
        if check_runs_fn is not None:
            raw_sups = exp.get("expectedSuperscripts")
            exp_sups = list(raw_sups) if isinstance(raw_sups, list) else None
            check_runs_fn(ctx, actual, list(exp["expectedItalics"]), errors, exp_sups)


def check_wire_plan_notes(
    vec_name: str,
    plan: dict[str, object],
    expected_notes: object,
    errors: list[str],
) -> None:
    if expected_notes is not None and expected_notes != []:
        shape_errs: list[str] = []
        validate_expected_notes_shape(expected_notes, vec_name, shape_errs, require_italics=False)
        if shape_errs:
            errors.extend(shape_errs)
            return
    _check_plan_notes_core(f"valid vector '{vec_name}'", plan, expected_notes, errors)


def check_golden_plan_notes(
    vec_name: str,
    plan: dict[str, object],
    expected_notes: object,
    errors: list[str],
    check_runs_fn: RunsChecker,
) -> None:
    _check_plan_notes_core(f"vector '{vec_name}'", plan, expected_notes, errors, check_runs_fn)


def _validate_bank_notes(
    plan: dict[str, object],
    primary: object,
    primary_name: str,
    exp_italics: object,
    italics_name: str,
    check_primary: Callable[[list[dict[str, object]], list[object]], str],
) -> str:
    if primary is not None and not isinstance(primary, list):
        raise TypeError(f"{primary_name} must be a list.")
    if exp_italics is not None and not isinstance(exp_italics, list):
        raise TypeError(f"{italics_name} must be a list.")
    if not primary and not exp_italics:
        return "unexpected_notes" if "notes" in plan else ""
    notes = plan.get("notes")
    if not isinstance(notes, list) or any(not isinstance(n, dict) for n in notes):
        return "notes_malformed"
    if exp_italics:
        for note in notes:
            runs = note.get("runs")
            if not isinstance(runs, list) or any(not isinstance(r, dict) for r in runs):
                return "notes_malformed"
    if primary:
        err = check_primary(notes, primary)
        if err:
            return err
    if exp_italics and [extract_styled_runs(n, "italic") for n in notes] != exp_italics:
        return "note_italic_runs_mismatch"
    return ""


def check_bank_card_notes(
    plan: dict[str, object],
    spec: dict[str, object],
    normalize_quotes_fn: Callable[[str], str],
) -> str:
    def _check_substrings(notes: list[dict[str, object]], note_subs: list[object]) -> str:
        if any(not isinstance(n.get("plain"), str) for n in notes):
            return "notes_malformed"
        notes_text = " | ".join(normalize_quotes_fn(str(n["plain"])) for n in notes)
        if any(normalize_quotes_fn(str(sub)) not in notes_text for sub in note_subs):
            return "note_substring_missing"
        return ""

    return _validate_bank_notes(
        plan,
        spec.get("noteSubstrings"),
        "noteSubstrings",
        spec.get("expectedNoteItalics"),
        "expectedNoteItalics",
        _check_substrings,
    )


def check_bank_oracle_notes(
    plan: dict[str, object],
    case: dict[str, object],
    normalize_quotes_fn: Callable[[str], str],
) -> str:
    def _check_expected_notes(notes: list[dict[str, object]], exp_notes: list[object]) -> str:
        if len(notes) != len(exp_notes):
            return "notes_mismatch"
        for actual, exp in zip(notes, exp_notes):
            if not isinstance(exp, dict):
                raise TypeError("expectedNotes entry must be an object.")
            if (
                not is_exact_int(actual.get("number"))
                or not isinstance(actual.get("clusterId"), str)
                or not isinstance(actual.get("plain"), str)
            ):
                return "notes_malformed"
            if (
                actual["number"] != exp["number"]
                or actual["clusterId"] != exp["clusterId"]
                or normalize_quotes_fn(actual["plain"]) != normalize_quotes_fn(str(exp["plain"]))
            ):
                return "notes_mismatch"
        return ""

    return _validate_bank_notes(
        plan,
        case.get("expectedNotes"),
        "expectedNotes",
        case.get("expectedNoteItalicRuns"),
        "expectedNoteItalicRuns",
        _check_expected_notes,
    )
