#!/usr/bin/env python3
"""Shared notes and superscript validation helpers across golden, wire-contract, and bank harnesses."""

from __future__ import annotations

from typing import Callable

RunsChecker = Callable[[str, dict[str, object], list[str], list[str], list[str] | None], None]


def is_exact_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def extract_styled_runs(entry: object, style_name: str) -> list[object]:
    runs = entry.get("runs", []) if isinstance(entry, dict) else []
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


def check_wire_plan_notes(
    vec_name: str,
    plan: dict[str, object],
    expected_notes: object,
    errors: list[str],
) -> None:
    if expected_notes is None or expected_notes == []:
        if "notes" in plan:
            errors.append(
                f"valid vector '{vec_name}': unexpected 'notes' key in plan when expectedNotes is omitted/empty"
            )
        return
    shape_errs: list[str] = []
    validate_expected_notes_shape(expected_notes, vec_name, shape_errs, require_italics=False)
    if shape_errs:
        errors.extend(shape_errs)
        return
    assert isinstance(expected_notes, list)
    actual_notes = plan.get("notes")
    if not isinstance(actual_notes, list):
        errors.append(f"valid vector '{vec_name}': CLI output 'notes' must be a list")
        return
    if len(actual_notes) != len(expected_notes):
        errors.append(
            f"valid vector '{vec_name}': notes count mismatch expected {len(expected_notes)}, got {len(actual_notes)}"
        )
        return
    for i, (actual, exp) in enumerate(zip(actual_notes, expected_notes)):
        if not isinstance(actual, dict):
            errors.append(f"valid vector '{vec_name}': notes[{i}] must be a JSON object")
            continue
        if not is_exact_int(actual.get("number")) or actual.get("number") != exp["number"]:
            errors.append(
                f"valid vector '{vec_name}': notes[{i}] number mismatch expected {exp['number']!r}, got {actual.get('number')!r}"
            )
        if actual.get("clusterId") != exp["clusterId"]:
            errors.append(
                f"valid vector '{vec_name}': notes[{i}] clusterId mismatch expected {exp['clusterId']!r}, got {actual.get('clusterId')!r}"
            )
        if actual.get("plain") != exp["plain"]:
            errors.append(
                f"valid vector '{vec_name}': notes[{i}] plain mismatch\n"
                f"  expected: {exp['plain']!r}\n  actual:   {actual.get('plain')!r}"
            )


def check_golden_plan_notes(
    vec_name: str,
    plan: dict[str, object],
    expected_notes: object,
    errors: list[str],
    check_runs_fn: RunsChecker,
) -> None:
    if not expected_notes:
        if "notes" in plan:
            errors.append(
                f"vector '{vec_name}': unexpected 'notes' key in plan when expectedNotes is omitted/empty"
            )
        return
    assert isinstance(expected_notes, list)
    actual_notes = plan.get("notes")
    if not isinstance(actual_notes, list):
        errors.append(f"vector '{vec_name}': CLI output 'notes' must be a list")
        return
    if len(actual_notes) != len(expected_notes):
        errors.append(
            f"vector '{vec_name}': notes count mismatch expected {len(expected_notes)}, got {len(actual_notes)}"
        )
        return
    for i, (actual, exp) in enumerate(zip(actual_notes, expected_notes)):
        if not isinstance(actual, dict):
            errors.append(f"vector '{vec_name}': notes[{i}] must be an object")
            continue
        ctx = f"vector '{vec_name}' notes[{i}]"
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
        raw_sups = exp.get("expectedSuperscripts")
        exp_sups = list(raw_sups) if isinstance(raw_sups, list) else None
        check_runs_fn(ctx, actual, list(exp["expectedItalics"]), errors, exp_sups)


def check_bank_card_notes(
    plan: dict[str, object],
    spec: dict[str, object],
    normalize_quotes_fn: Callable[[str], str],
) -> str:
    note_subs = spec.get("noteSubstrings")
    exp_italics = spec.get("expectedNoteItalics")
    if note_subs is not None and not isinstance(note_subs, list):
        raise TypeError("noteSubstrings must be a list.")
    if exp_italics is not None and not isinstance(exp_italics, list):
        raise TypeError("expectedNoteItalics must be a list.")
    if not note_subs and not exp_italics:
        return "unexpected_notes" if "notes" in plan else ""
    notes = plan.get("notes")
    if not isinstance(notes, list) or any(not isinstance(n, dict) for n in notes):
        return "notes_malformed"
    if note_subs:
        if any(not isinstance(n.get("plain"), str) for n in notes):
            return "notes_malformed"
        notes_text = " | ".join(normalize_quotes_fn(str(n["plain"])) for n in notes)
        if any(normalize_quotes_fn(str(sub)) not in notes_text for sub in note_subs):
            return "note_substring_missing"
    if exp_italics:
        actual_italics = [extract_styled_runs(n, "italic") for n in notes]
        if actual_italics != exp_italics:
            return "note_italic_runs_mismatch"
    return ""


def check_bank_oracle_notes(
    plan: dict[str, object],
    case: dict[str, object],
    normalize_quotes_fn: Callable[[str], str],
) -> str:
    exp_notes = case.get("expectedNotes")
    exp_italics = case.get("expectedNoteItalicRuns")
    if exp_notes is not None and not isinstance(exp_notes, list):
        raise TypeError("expectedNotes must be a list.")
    if exp_italics is not None and not isinstance(exp_italics, list):
        raise TypeError("expectedNoteItalicRuns must be a list.")
    if not exp_notes and not exp_italics:
        return "unexpected_notes" if "notes" in plan else ""
    notes = plan.get("notes")
    if not isinstance(notes, list) or any(not isinstance(n, dict) for n in notes):
        return "notes_malformed"
    if exp_notes:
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
    if exp_italics:
        actual_italics = [extract_styled_runs(n, "italic") for n in notes]
        if actual_italics != exp_italics:
            return "note_italic_runs_mismatch"
    return ""
