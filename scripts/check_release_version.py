#!/usr/bin/env python3
"""Gate 10: Validate release version parity across lakefile.toml, CHANGELOG.md, contracts, tags, and gate stamp."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import platform
import re
import stat
import subprocess
import sys
import time
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SEMVER_RE = re.compile(r"^\d+\.\d+\.\d+$")
TAG_RE = re.compile(r"^v(\d+\.\d+\.\d+)$")
CHANGELOG_RELEASE_RE = re.compile(r"^##\s+(\d+\.\d+\.\d+)\s+-\s+(\d{4}-\d{2}-\d{2})\s*$")
CONTRACT_FILES = (
    "contracts/ctr13-wire-schema.json",
    "contracts/apa7-wire-schema.json",
    "contracts/harvard-au-wire-schema.json",
    "contracts/ieee-wire-schema.json",
    "contracts/ctr13-traceability.json",
    "contracts/apa7-traceability.json",
    "contracts/harvard-au-traceability.json",
    "contracts/ieee-traceability.json",
)
DEFAULT_MAX_STAMP_AGE = 3600
MAX_FUTURE_SKEW = 60


def env_with_elan() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = env.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return env


def detect_python_version() -> str:
    return platform.python_version()


def detect_lean_version(root: Path | None = None) -> str | None:
    try:
        proc = subprocess.run(
            ["lean", "--version"],
            cwd=root or ROOT,
            env=env_with_elan(),
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    for line in proc.stdout.splitlines():
        text = line.strip()
        if text:
            return text
    return None


def resolve_git_dir(root: Path) -> Path | None:
    proc = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--git-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    raw = proc.stdout.strip()
    if not raw:
        return None
    path = Path(raw)
    return path.resolve() if path.is_absolute() else (root / path).resolve()


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def parse_lakefile_version(root: Path) -> tuple[str | None, list[str]]:
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file():
        return None, ["lakefile.toml is missing."]
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return None, [f"lakefile.toml failed to parse: {exc}"]
    version = data.get("version")
    if not isinstance(version, str) or not SEMVER_RE.match(version):
        return None, [f"lakefile.toml 'version' must be valid X.Y.Z semver (got {version!r})."]
    return version, []


def parse_changelog_latest(root: Path) -> tuple[tuple[str, str] | None, list[str]]:
    changelog = root / "CHANGELOG.md"
    if not changelog.is_file():
        return None, ["CHANGELOG.md is missing."]
    text = changelog.read_text(encoding="utf-8")
    headings = [line.strip() for line in text.splitlines() if line.startswith("## ")]
    release_headings = [h for h in headings if h.lower() != "## unreleased"]
    if not release_headings:
        return None, ["CHANGELOG.md has no dated release heading matching '## X.Y.Z - YYYY-MM-DD'."]
    latest = release_headings[0]
    match = CHANGELOG_RELEASE_RE.match(latest)
    if not match:
        return None, [f"CHANGELOG.md latest release heading '{latest}' must match '## X.Y.Z - YYYY-MM-DD'."]
    version, date_str = match.group(1), match.group(2)
    try:
        dt.date.fromisoformat(date_str)
    except ValueError:
        return None, [f"CHANGELOG.md release heading '{latest}' has invalid ISO date '{date_str}'."]
    return (version, date_str), []


def validate_contracts(root: Path) -> tuple[dict[str, int], list[str]]:
    versions: dict[str, int] = {}
    errors: list[str] = []
    for rel in CONTRACT_FILES:
        path = root / rel
        if not path.is_file():
            errors.append(f"{rel} is missing.")
            continue
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append(f"{rel} is not valid JSON: {exc}")
            continue
        if not isinstance(payload, dict):
            errors.append(f"{rel} top-level JSON value must be an object.")
            continue
        sv = payload.get("schemaVersion")
        if isinstance(sv, bool) or not isinstance(sv, int) or sv < 1:
            errors.append(f"{rel} must define positive integer 'schemaVersion' (got {sv!r}).")
            continue
        versions[rel] = sv
    return versions, errors


def verify_git_tag(root: Path, tag: str) -> list[str]:
    errors: list[str] = []
    obj_type = _git(root, "cat-file", "-t", f"refs/tags/{tag}")
    if obj_type.returncode != 0:
        return [
            f"git tag '{tag}' does not exist locally "
            f"(create an annotated tag via 'python3 scripts/tag_release.py --tag {tag}')."
        ]
    if obj_type.stdout.strip() != "tag":
        errors.append(f"git tag '{tag}' is a {obj_type.stdout.strip()!r} object; an annotated tag ('tag') is required.")
    tag_commit_proc = _git(root, "rev-parse", f"refs/tags/{tag}^{{commit}}")
    head_proc = _git(root, "rev-parse", "HEAD")
    if tag_commit_proc.returncode != 0 or head_proc.returncode != 0:
        errors.append(f"failed to resolve commit SHA for tag '{tag}' or HEAD.")
        return errors
    tag_commit = tag_commit_proc.stdout.strip()
    head_sha = head_proc.stdout.strip()
    if tag_commit != head_sha:
        errors.append(f"git tag '{tag}' points to {tag_commit[:12]}, not HEAD ({head_sha[:12]}).")
    main_ref = None
    for candidate in ("refs/heads/main", "refs/remotes/origin/main"):
        if _git(root, "rev-parse", "--verify", "--quiet", candidate).returncode == 0:
            main_ref = candidate
            break
    if main_ref is None:
        errors.append("cannot verify 'main' ancestry: neither refs/heads/main nor refs/remotes/origin/main exists.")
    else:
        anc = _git(root, "merge-base", "--is-ancestor", tag_commit, main_ref)
        if anc.returncode != 0:
            errors.append(f"git tag '{tag}' commit {tag_commit[:12]} is not an ancestor of {main_ref}.")
    return errors


def validate_gate_stamp(
    root: Path,
    max_age: int = DEFAULT_MAX_STAMP_AGE,
    now_epoch: float | None = None,
) -> list[str]:
    git_dir = resolve_git_dir(root)
    if git_dir is None:
        return ["not inside a git repository; cannot locate gate-stamp.json."]
    stamp_path = git_dir / "gate-stamp.json"
    if not stamp_path.is_file():
        return [f"missing gate stamp at {stamp_path}; run 'python3 scripts/run_gates.py' on a clean tree first."]
    errors: list[str] = []
    if os.name == "posix":
        mode = stat.S_IMODE(stamp_path.stat().st_mode)
        if mode != 0o600:
            errors.append(f"gate-stamp.json has mode {mode:04o}; required mode is 0600 (re-run 'python3 scripts/run_gates.py').")
    try:
        stamp = json.loads(stamp_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return errors + [f"gate-stamp.json is invalid JSON: {exc}"]
    if not isinstance(stamp, dict):
        return errors + ["gate-stamp.json must contain a JSON object."]

    sv = stamp.get("schemaVersion")
    if isinstance(sv, bool) or sv != 1:
        errors.append(f"gate-stamp.json schemaVersion must be 1 (got {sv!r}).")

    ts = stamp.get("generatedAtEpoch")
    now = time.time() if now_epoch is None else now_epoch
    if isinstance(ts, bool) or not isinstance(ts, (int, float)):
        errors.append("gate-stamp.json missing numeric 'generatedAtEpoch'.")
    else:
        age = now - float(ts)
        if age < -MAX_FUTURE_SKEW:
            errors.append(f"gate-stamp.json timestamp is {-int(age)}s in the future; re-run 'python3 scripts/run_gates.py'.")
        elif age > max_age:
            errors.append(f"gate-stamp.json is stale ({int(age)}s old, max {max_age}s); re-run 'python3 scripts/run_gates.py'.")

    head_proc = _git(root, "rev-parse", "HEAD")
    head_sha = head_proc.stdout.strip() if head_proc.returncode == 0 else ""
    if not head_sha or stamp.get("commitSha") != head_sha:
        errors.append(f"gate-stamp.json commitSha {stamp.get('commitSha')!r} does not match HEAD {head_sha!r}.")

    if stamp.get("cleanTree") is not True:
        errors.append("gate-stamp.json was generated on a dirty working tree (cleanTree != true); commit changes and re-run 'python3 scripts/run_gates.py'.")
    status_proc = _git(root, "status", "--porcelain")
    if status_proc.returncode != 0 or status_proc.stdout.strip():
        errors.append("working tree is dirty; commit or clean changes before verifying release stamp.")

    cur_py = detect_python_version()
    if stamp.get("pythonVersion") != cur_py:
        errors.append(f"gate-stamp.json pythonVersion {stamp.get('pythonVersion')!r} does not match current Python {cur_py!r}.")

    stamp_lean = stamp.get("leanVersion")
    if not isinstance(stamp_lean, str) or not stamp_lean.strip() or stamp_lean.strip().lower() == "unknown":
        errors.append("gate-stamp.json missing valid 'leanVersion' (cannot be empty or 'unknown').")
    else:
        cur_lean = detect_lean_version(root)
        if cur_lean is None:
            errors.append("cannot determine current Lean version via 'lean --version' to verify gate-stamp.json.")
        elif stamp_lean != cur_lean:
            errors.append(f"gate-stamp.json leanVersion {stamp_lean!r} does not match current Lean {cur_lean!r}.")

    gates_passed = stamp.get("gatesPassed")
    if isinstance(gates_passed, bool) or not isinstance(gates_passed, int) or gates_passed < 1:
        errors.append(f"gate-stamp.json gatesPassed must be a positive integer (got {gates_passed!r}).")
    return errors


def check_release(
    root: Path,
    tag: str | None = None,
    verify_tag: bool = False,
    check_stamp: bool = False,
    max_stamp_age: int = DEFAULT_MAX_STAMP_AGE,
    now_epoch: float | None = None,
) -> tuple[list[str], str]:
    errors: list[str] = []
    lake_ver, lake_errs = parse_lakefile_version(root)
    errors.extend(lake_errs)

    cl_info, cl_errs = parse_changelog_latest(root)
    errors.extend(cl_errs)
    if lake_ver and cl_info and lake_ver != cl_info[0]:
        errors.append(
            f"version mismatch: lakefile.toml has '{lake_ver}' but CHANGELOG.md latest release heading has '{cl_info[0]}'."
        )

    contract_versions, contract_errs = validate_contracts(root)
    errors.extend(contract_errs)

    effective_tag = tag
    if tag is not None:
        m = TAG_RE.match(tag)
        if not m:
            errors.append(f"tag '{tag}' must match 'vX.Y.Z' (example: 'v0.1.0').")
        elif lake_ver and m.group(1) != lake_ver:
            errors.append(
                f"tag '{tag}' does not match lakefile.toml version '{lake_ver}' (expected 'v{lake_ver}')."
            )
    elif verify_tag and lake_ver:
        effective_tag = f"v{lake_ver}"

    if verify_tag:
        if not effective_tag or not TAG_RE.match(effective_tag):
            errors.append("cannot run --verify-git-tag without a valid 'vX.Y.Z' tag.")
        else:
            errors.extend(verify_git_tag(root, effective_tag))

    if check_stamp:
        errors.extend(validate_gate_stamp(root, max_age=max_stamp_age, now_epoch=now_epoch))

    cl_date = cl_info[1] if cl_info else "unknown"
    sv_desc = ", ".join(f"{Path(k).name}=v{v}" for k, v in sorted(contract_versions.items()))
    extras: list[str] = []
    if tag:
        extras.append(f"tag={tag}")
    if verify_tag:
        extras.append("git-tag=verified")
    if check_stamp:
        extras.append("gate-stamp=fresh+0600")
    extra_str = f"; {', '.join(extras)}" if extras else ""
    summary = f"version {lake_ver or 'unknown'}, changelog {cl_date}, contracts [{sv_desc}]{extra_str}"
    return errors, summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--tag", default=None, help="Expected release tag in vX.Y.Z format.")
    parser.add_argument(
        "--verify-git-tag",
        action="store_true",
        help="Verify annotated git tag exists on HEAD and is an ancestor of main.",
    )
    parser.add_argument(
        "--check-stamp",
        action="store_true",
        help="Verify fresh (<=3600s) 0600 gate-stamp.json bound to HEAD, clean tree, and tool versions.",
    )
    parser.add_argument("--max-stamp-age", type=int, default=DEFAULT_MAX_STAMP_AGE)
    args = parser.parse_args(argv)

    errors, summary = check_release(
        args.root.resolve(),
        tag=args.tag,
        verify_tag=args.verify_git_tag,
        check_stamp=args.check_stamp,
        max_stamp_age=args.max_stamp_age,
    )
    if errors:
        print(f"check_release_version: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            "Fix: align lakefile.toml version, CHANGELOG.md '## X.Y.Z - YYYY-MM-DD', and contracts/*.json, "
            "and re-run 'python3 scripts/run_gates.py' on a clean tree before tagging."
        )
        return 1
    print(f"check_release_version: PASS ({summary})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
