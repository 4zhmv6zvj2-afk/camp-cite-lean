#!/usr/bin/env python3
"""Lean and golden-JSON test integrity checks for Gate 7b."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import style_registry  # noqa: E402

GOLDEN_VECTOR_FILES = style_registry.GOLDEN_VECTOR_FILES
CROSS_STYLE_BANK = Path("Tests") / "CrossStyleSyntheticBank.json"

DECL_START_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|example)\b(?:[ \t]+(?P<name>[A-Za-z0-9_']+))?"
)
BLOCK_BOUNDARY_RE = re.compile(
    r"^[ \t]*(?:@\[|(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|example|def|abbrev|inductive|structure|class|instance|axiom|opaque|namespace|section|end|open|variable|universe)\b)"
)
LEAN_ASSERT_TRUE_LIT_RE = re.compile(
    r'\bassertTrue\s+"(?:\\.|[^"\\])*"\s+(?:\(\s*)*'
    r'(?:true|!\s*false|not\s+false)(?:\s*\))*\s*(?:\n|$)'
)


def strip_lean(src: str, mask_strings: bool = True) -> str:
    """Replace comments (and optionally string interiors) 1-for-1 with spaces, preserving newlines."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == "'" and not (i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'")):
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append(src[i : i + 4])
                i += 4
            elif i + 2 < n and src[i + 1] not in ("'", "\n") and src[i + 2] == "'":
                out.append(src[i : i + 3])
                i += 3
            else:
                out.append(ch)
                i += 1
        elif ch == '"':
            out.append('"')
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    nxt_c = src[i + 1]
                    if mask_strings:
                        out.append(" ")
                        out.append("\n" if nxt_c == "\n" else " ")
                    else:
                        out.append(c)
                        out.append(nxt_c)
                    i += 2
                elif c == '"':
                    out.append('"')
                    i += 1
                    break
                else:
                    if mask_strings:
                        out.append("\n" if c == "\n" else " ")
                    else:
                        out.append(c)
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _find_first_top_level_colon(text: str, start: int, end: int) -> int:
    depth = 0
    i = start
    while i < end:
        ch = text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == ":":
            prev = text[i - 1] if i > start else ""
            nxt = text[i + 1] if i + 1 < end else ""
            if prev != ":" and nxt not in (":", "="):
                return i
        i += 1
    return -1


def _find_body_split(text: str, start: int, end: int) -> tuple[int, str]:
    depth = 0
    i = start
    while i < end:
        ch = text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == ":" and i + 1 < end and text[i + 1] == "=":
                return i, ":="
            if ch == "|" and (i == start or text[i - 1] in " \t\n"):
                return i, "|"
        i += 1
    return -1, ""


def _strip_outer_parens_and_foralls(masked: str, start: int, end: int) -> tuple[int, int]:
    while True:
        while start < end and masked[start].isspace():
            start += 1
        while end > start and masked[end - 1].isspace():
            end -= 1
        if start < end and masked[start] == "(" and masked[end - 1] == ")":
            depth = 0
            closes_at_end = True
            for i in range(start, end - 1):
                if masked[i] in "([{⦃":
                    depth += 1
                elif masked[i] in ")]}⦄":
                    depth -= 1
                    if depth == 0:
                        closes_at_end = False
                        break
            if closes_at_end:
                start += 1
                end -= 1
                continue
        sub = masked[start:end]
        if sub.startswith("∀") or re.match(r"^forall\b", sub):
            depth = 0
            comma = -1
            for i in range(start, end):
                ch = masked[i]
                if ch in "([{⦃":
                    depth += 1
                elif ch in ")]}⦄" and depth > 0:
                    depth -= 1
                elif depth == 0 and ch == ",":
                    comma = i
                    break
            if comma != -1:
                start = comma + 1
                continue
        break
    return start, end


def _find_top_level_eq(masked: str, start: int, end: int) -> int:
    depth = 0
    eq_pos = -1
    for i in range(start, end):
        ch = masked[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == "=":
            prev = masked[i - 1] if i > start else ""
            nxt = masked[i + 1] if i + 1 < end else ""
            if prev not in ":!<>=" and nxt not in "=>":
                if eq_pos != -1:
                    return -1
                eq_pos = i
    return eq_pos


def _iter_lean_decl_spans(masked: str) -> list[tuple[str, int, int, int]]:
    lines = masked.splitlines(keepends=True)
    offsets: list[int] = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line)
    spans: list[tuple[str, int, int, int]] = []
    idx, total = 0, len(lines)
    while idx < total:
        m = DECL_START_RE.match(lines[idx])
        if not m:
            idx += 1
            continue
        indent = len(m.group("indent"))
        name = m.group("name") or "<anonymous>"
        start_off = offsets[idx] + m.end()
        lineno = idx + 1
        j = idx + 1
        while j < total:
            line = lines[j]
            if line.strip():
                cur_indent = len(line) - len(line.lstrip(" \t"))
                if cur_indent <= indent and BLOCK_BOUNDARY_RE.match(line):
                    break
            j += 1
        end_off = offsets[j] if j < total else len(masked)
        spans.append((name, lineno, start_off, end_off))
        idx = j
    return spans


def check_lean_tests_and_proofs(root: Path) -> tuple[list[str], int]:
    errors: list[str] = []
    lean_files: list[Path] = []
    tests_dir = root / "Tests"
    if tests_dir.is_dir():
        lean_files.extend(sorted(tests_dir.rglob("*.lean")))
    camp_dir = root / "CampCite"
    if camp_dir.is_dir():
        for p in sorted(camp_dir.rglob("*.lean")):
            if "Proofs" in p.parts or p.name.endswith(("Proofs.lean", "Smoke.lean")):
                lean_files.append(p)
    for path in lean_files:
        rel = path.relative_to(root).as_posix()
        try:
            raw = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            errors.append(f"{rel}: failed to read file: {exc}")
            continue
        masked = strip_lean(raw, mask_strings=True)
        no_comments = strip_lean(raw, mask_strings=False)
        for name, lineno, start_off, end_off in _iter_lean_decl_spans(masked):
            colon_pos = _find_first_top_level_colon(masked, start_off, end_off)
            if colon_pos == -1:
                continue
            body_pos, body_kind = _find_body_split(masked, colon_pos + 1, end_off)
            prop_end = body_pos if body_pos != -1 else end_off
            p_start, p_end = _strip_outer_parens_and_foralls(masked, colon_pos + 1, prop_end)
            prop_text = " ".join(no_comments[p_start:p_end].split())
            proof_text = masked[body_pos + len(body_kind) : end_off].strip() if body_pos != -1 else ""
            trivial_body = bool(
                re.fullmatch(r"(?:by\s+)?trivial", proof_text)
                or (body_kind == "|" and re.fullmatch(r"[^=]+=>\s*(?:by\s+)?trivial", proof_text))
            )
            if prop_text == "True" or trivial_body:
                errors.append(
                    f"{rel}:{lineno}: tautological Lean declaration '{name}' proves True/trivial"
                )
                continue
            eq_pos = _find_top_level_eq(masked, p_start, p_end)
            if eq_pos != -1:
                lhs = " ".join(no_comments[p_start:eq_pos].split())
                rhs = " ".join(no_comments[eq_pos + 1 : p_end].split())
                if lhs and lhs == rhs:
                    errors.append(
                        f"{rel}:{lineno}: tautological self-equality '{name}' ({lhs} = {rhs})"
                    )
        if rel.startswith("Tests/"):
            for m in LEAN_ASSERT_TRUE_LIT_RE.finditer(no_comments):
                lineno = no_comments[: m.start()].count("\n") + 1
                errors.append(f"{rel}:{lineno}: tautological literal 'assertTrue ... true'")
    return errors, len(lean_files)


def _has_nonempty_str(val: object) -> bool:
    return isinstance(val, list) and any(isinstance(s, str) and bool(s) for s in val)


def check_golden_vectors(root: Path) -> tuple[list[str], int]:
    errors: list[str] = []
    checked = 0
    for rel in GOLDEN_VECTOR_FILES:
        path = root / rel
        if not path.is_file():
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append(f"{rel.as_posix()}: failed to read golden vectors: {exc}")
            continue
        vectors = data.get("vectors") if isinstance(data, dict) else None
        if not isinstance(vectors, list):
            errors.append(f"{rel.as_posix()}: expected JSON object with list 'vectors'")
            continue
        for idx, vec in enumerate(vectors):
            if not isinstance(vec, dict):
                errors.append(f"{rel.as_posix()}: vectors[{idx}] must be a JSON object")
                continue
            checked += 1
            name = vec.get("name", f"vectors[{idx}]")
            has_notes = isinstance(vec.get("expectedNotes"), list) and bool(vec.get("expectedNotes"))
            if not (vec.get("expectedClusters") or vec.get("expectedBibliography") or vec.get("expectedDiagnosticCodes") or has_notes):
                errors.append(
                    f"{rel.as_posix()}: vector '{name}' has no non-empty cluster, bibliography, notes, or diagnostic assertions"
                )
    bank_path = root / CROSS_STYLE_BANK
    if bank_path.is_file():
        try:
            bank = json.loads(bank_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append(f"{CROSS_STYLE_BANK.as_posix()}: failed to read bank: {exc}")
            return errors, checked
        cards = bank.get("cards") if isinstance(bank, dict) else None
        if not isinstance(cards, list):
            errors.append(f"{CROSS_STYLE_BANK.as_posix()}: expected JSON object with list 'cards'")
            return errors, checked
        for idx, card in enumerate(cards):
            if not isinstance(card, dict) or not isinstance(card.get("styles"), dict):
                errors.append(f"{CROSS_STYLE_BANK.as_posix()}: cards[{idx}] must be an object with dict 'styles'")
                continue
            cid = card.get("id", f"cards[{idx}]")
            for style, spec in card["styles"].items():
                if not isinstance(spec, dict) or spec.get("unsupported") is True:
                    continue
                checked += 1
                has_check = (
                    _has_nonempty_str(spec.get("bibSubstrings"))
                    or _has_nonempty_str(spec.get("inTextSubstrings"))
                    or _has_nonempty_str(spec.get("noteSubstrings"))
                    or ("expectedItalics" in spec)
                    or ("expectedNoteItalics" in spec)
                )
                if not has_check:
                    errors.append(
                        f"{CROSS_STYLE_BANK.as_posix()}: card '{cid}' ({style}) has no non-empty output assertions"
                    )
    return errors, checked
