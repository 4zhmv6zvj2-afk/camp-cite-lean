#!/usr/bin/env python3
"""Enforce per-file non-blank line caps and total tracked source LOC ceiling."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

LEAN_FILE_CAP = 400
PY_FILE_CAP = 350
TOTAL_LOC_CEILING = 35000
AGENTS_MD_MAX_BYTES = 2048

IGNORED_DIRS = {".lake", ".git", "__pycache__", "local-references", "local-oracle", "plans", "build"}


def count_non_blank_lines(path: Path) -> int:
    return sum(1 for line in path.read_text(encoding="utf-8").splitlines() if line.strip())


def iter_source_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(root).parts
        if any(part in IGNORED_DIRS for part in rel_parts):
            continue
        if path.suffix in {".lean", ".py"}:
            files.append(path)
    return files


def check_sizes(root: Path, lean_cap: int, py_cap: int, total_ceiling: int) -> tuple[list[str], int, int]:
    errors: list[str] = []
    total_loc = 0
    files = iter_source_files(root)
    for path in files:
        rel = path.relative_to(root).as_posix()
        loc = count_non_blank_lines(path)
        total_loc += loc
        cap = lean_cap if path.suffix == ".lean" else py_cap
        if loc > cap:
            errors.append(
                f"{rel}: {loc} non-blank lines exceeds cap of {cap} "
                "(split by section/module rather than golfing)."
            )
    if total_loc > total_ceiling:
        errors.append(
            f"total tracked source LOC is {total_loc}, exceeding ceiling {total_ceiling} "
            "(ask maintainer approval before raising TOTAL_LOC_CEILING)."
        )
    agents_md = root / "AGENTS.md"
    if agents_md.exists():
        size = agents_md.stat().st_size
        if size > AGENTS_MD_MAX_BYTES:
            errors.append(
                f"AGENTS.md is {size} bytes (cap {AGENTS_MD_MAX_BYTES} bytes); "
                "move detailed gate prose to docs/gates.md or scripts/."
            )
    return errors, len(files), total_loc


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--lean-cap", type=int, default=LEAN_FILE_CAP)
    parser.add_argument("--py-cap", type=int, default=PY_FILE_CAP)
    parser.add_argument("--total-ceiling", type=int, default=TOTAL_LOC_CEILING)
    args = parser.parse_args(argv)
    errors, count, total_loc = check_sizes(
        args.root.resolve(), args.lean_cap, args.py_cap, args.total_ceiling
    )
    if errors:
        print(f"check_file_sizes: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        return 1
    print(
        f"check_file_sizes: PASS ({count} source files, {total_loc}/{args.total_ceiling} "
        f"non-blank LOC; caps .lean<={args.lean_cap}, .py<={args.py_cap})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
