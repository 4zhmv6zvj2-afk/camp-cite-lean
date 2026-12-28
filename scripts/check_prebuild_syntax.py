#!/usr/bin/env python3
"""Pre-build comment/string-aware Lean lexer banning compile-time IO/escapes."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

BANNED_COMMANDS = (
    "#eval",
    "#run",
    "#print",
    "set_option",
    "initialize",
    "builtin_initialize",
    "elab",
    "macro",
    "macro_rules",
    "command_elab",
    "term_elab",
    "tactic_elab",
    "syntax",
)

BANNED_ATTR_PATTERNS = (
    re.compile(r"@\[[^\]]*\binit\b[^\]]*\]"),
    re.compile(r"@\[[^\]]*\bextern\b[^\]]*\]"),
    re.compile(r"@\[[^\]]*\bimplemented_by\b[^\]]*\]"),
    re.compile(r"@\[[^\]]*\bcsimp\b[^\]]*\]"),
)

BANNED_CMD_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])("
    + "|".join(re.escape(cmd) for cmd in BANNED_COMMANDS)
    + r")(?![A-Za-z0-9_'.])"
)

DECIDE_NATIVE_RE = re.compile(r"\b(?:native_decide|decide\s*\+\s*native|bv_decide)\b")


def strip_comments_and_strings(source: str) -> str:
    """Replace Lean comments and string/char literals with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    out.append("\n" if source[i + 1] == "\n" else "  ")
                    i += 2
                elif c == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
        elif ch == "'" and i + 2 < n and (source[i + 2] == "'" or source[i + 1] == "\\"):
            out.append(" ")
            i += 1
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif c == "'":
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_file(path: Path, root: Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_and_strings(text)
    rel = path.relative_to(root).as_posix()
    findings: list[str] = []
    for lineno, line in enumerate(code.splitlines(), start=1):
        for m in BANNED_CMD_RE.finditer(line):
            token = m.group(1)
            findings.append(
                f"{rel}:{lineno}: banned directive '{token}' "
                "(remove it; CampCite/ forbids compile-time IO, metaprogramming, and inline set_option)"
            )
        for pat in BANNED_ATTR_PATTERNS:
            for m in pat.finditer(line):
                findings.append(
                    f"{rel}:{lineno}: banned attribute '{m.group(0)}' "
                    "(remove it; CampCite/ forbids native/extern/init escape hatches)"
                )
        for m in DECIDE_NATIVE_RE.finditer(line):
            findings.append(
                f"{rel}:{lineno}: banned proof tactic '{m.group(0)}' "
                "(use kernel-checked 'rfl' or 'decide' instead)"
            )
    return findings


def collect_lean_files(root: Path, targets: list[str]) -> list[Path]:
    files: list[Path] = []
    for target in targets:
        p = root / target
        if p.is_file() and p.suffix == ".lean":
            files.append(p)
        elif p.is_dir():
            files.extend(sorted(p.rglob("*.lean")))
    return sorted(set(files))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument(
        "--targets",
        nargs="+",
        default=["CampCite.lean", "CampCite", "Tests"],
        help="Relative files/directories under --root to scan",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    files = collect_lean_files(root, args.targets)
    if not files:
        print(
            "check_prebuild_syntax: FAIL — no .lean files found under "
            + ", ".join(args.targets)
        )
        return 2

    findings: list[str] = []
    for path in files:
        findings.extend(scan_file(path, root))

    if findings:
        print(f"check_prebuild_syntax: FAIL ({len(findings)} violation(s))")
        for f in findings:
            print(f"  - {f}")
        print(
            "Fix: remove the flagged directive/attribute from CampCite/ "
            "before running lake build."
        )
        return 1

    print(f"check_prebuild_syntax: PASS ({len(files)} Lean file(s) scanned)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
