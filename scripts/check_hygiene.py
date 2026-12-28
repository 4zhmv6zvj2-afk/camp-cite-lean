#!/usr/bin/env python3
"""Scan working tree and git history for forbidden paths, secrets, U+00B7, non-RFC emails, and handbook PDFs."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

IGNORED_DIRS = {".lake", ".git", "__pycache__", "build"}
GITIGNORED_LOCAL_DIRS = {"local-references", "local-oracle", "plans"}
ALLOWED_EMAIL_DOMAINS = {"example.com", "example.org", "example.invalid", "users.noreply.github.com"}

TEXT_EXTENSIONS = {".lean", ".py", ".md", ".toml", ".json", ".yml", ".yaml", ".sh", ".txt", ""}
FORBIDDEN_HISTORY_RE = re.compile(r"(^|/)(local-oracle|local-references)(/|$)|\.pdf$", re.IGNORECASE)

# Patterns assembled without literal forbidden strings matching this file itself.
HOME_PATH_RE = re.compile(r"(?:/Users/|/home/|[A-Za-z]:\\Users\\)([A-Za-z0-9._-]+)")
VOLUME_PATH_RE = re.compile(r"/Volumes/([A-Za-z0-9._ -]+)")
ALLOWED_PLACEHOLDERS = {"student", "example", "user", "runner"}
SECRET_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("GitHub token", re.compile(r"\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{20,}\b")),
    ("GitHub fine-grained token", re.compile(r"\bgithub_pat_[A-Za-z0-9_]{20,}\b")),
    ("API key prefix", re.compile(r"\bsk-[A-Za-z0-9_-]{20,}\b")),
    ("Private key block", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
)
EMAIL_RE = re.compile(r"\b[A-Za-z0-9._%+-]+@([A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
MIDDLE_DOT = "\u00b7"


def is_text_file(path: Path) -> bool:
    if path.name in {"LICENSE", ".gitattributes", ".gitignore", "lean-toolchain", "pre-push"}:
        return True
    if path.suffix.lower() not in TEXT_EXTENSIONS:
        return False
    try:
        data = path.read_bytes()
    except OSError:
        return False
    return b"\x00" not in data


def scan_content(rel: str, text: str) -> list[str]:
    errors: list[str] = []
    if rel == "scripts/check_hygiene.py":
        return errors
    for lineno, line in enumerate(text.splitlines(), start=1):
        if MIDDLE_DOT in line:
            errors.append(
                f"{rel}:{lineno}: contains literal U+00B7 middle dot "
                "(replace with '-' or plain punctuation)."
            )
        for m in HOME_PATH_RE.finditer(line):
            user = m.group(1)
            if user.lower() not in ALLOWED_PLACEHOLDERS:
                errors.append(
                    f"{rel}:{lineno}: contains real home path user '{user}' "
                    "(use placeholder 'student', 'example', or 'user')."
                )
        for m in VOLUME_PATH_RE.finditer(line):
            vol = m.group(1).strip().split("/")[0]
            if vol.lower() not in ALLOWED_PLACEHOLDERS:
                errors.append(
                    f"{rel}:{lineno}: contains mounted volume path '/Volumes/{vol}' "
                    "(remove absolute machine paths)."
                )
        for label, pat in SECRET_PATTERNS:
            if pat.search(line):
                errors.append(f"{rel}:{lineno}: potential secret detected ({label}).")
        for m in EMAIL_RE.finditer(line):
            domain = m.group(1).lower()
            if domain not in ALLOWED_EMAIL_DOMAINS:
                errors.append(
                    f"{rel}:{lineno}: non-RFC email domain '{domain}' "
                    "(use example.com/example.org/example.invalid or users.noreply.github.com)."
                )
    return errors


def check_working_tree(root: Path) -> tuple[list[str], int]:
    errors: list[str] = []
    scanned = 0
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel_path = path.relative_to(root)
        parts = set(rel_path.parts)
        if parts & IGNORED_DIRS or parts & GITIGNORED_LOCAL_DIRS:
            continue
        rel = rel_path.as_posix()
        if FORBIDDEN_HISTORY_RE.search(rel):
            errors.append(f"{rel}: forbidden reference/PDF file in working tree.")
            continue
        if not is_text_file(path):
            continue
        scanned += 1
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        errors.extend(scan_content(rel, text))
    return errors, scanned


def check_git_history(root: Path) -> list[str]:
    git_dir = root / ".git"
    if not git_dir.exists():
        return []
    errors: list[str] = []
    # Check currently tracked files (even if gitignored).
    tracked = subprocess.run(
        ["git", "-C", str(root), "ls-files"],
        capture_output=True,
        text=True,
        check=False,
    )
    if tracked.returncode == 0:
        for line in tracked.stdout.splitlines():
            if line and FORBIDDEN_HISTORY_RE.search(line):
                errors.append(
                    f"git tracked file '{line}' is forbidden "
                    "(never commit local-oracle/, local-references/, or PDFs)."
                )
    # Check full reachable commit history.
    log = subprocess.run(
        ["git", "-C", str(root), "log", "--all", "--pretty=format:", "--name-only"],
        capture_output=True,
        text=True,
        check=False,
    )
    if log.returncode == 0:
        seen: set[str] = set()
        for line in log.stdout.splitlines():
            if line and line not in seen and FORBIDDEN_HISTORY_RE.search(line):
                seen.add(line)
                errors.append(
                    f"git history contains forbidden path '{line}' "
                    "(rewrite history to remove local-oracle/, local-references/, or PDFs)."
                )
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--skip-history", action="store_true")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    errors, scanned = check_working_tree(root)
    if not args.skip_history:
        errors.extend(check_git_history(root))
    if errors:
        print(f"check_hygiene: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            "Fix: remove forbidden paths, secrets, U+00B7 middle dots, non-RFC emails, "
            "or PDF/local-oracle files."
        )
        return 1
    history_note = "working tree only" if args.skip_history else "working tree + git history"
    print(f"check_hygiene: PASS ({scanned} file(s) scanned; {history_note} clean)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
