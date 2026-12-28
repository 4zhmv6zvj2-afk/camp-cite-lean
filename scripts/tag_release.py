#!/usr/bin/env python3
"""Create a verified annotated release tag (vX.Y.Z) on clean main after fresh gate verification."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPT_DIR = Path(__file__).resolve().parent
TAG_RE = re.compile(r"^v(\d+\.\d+\.\d+)$")
DEFAULT_MAX_STAMP_AGE = 3600


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def _fail(reason: str, fix: str) -> int:
    print(f"tag_release: FAIL — {reason}")
    print(f"Fix: {fix}")
    return 1


def create_release_tag(
    root: Path,
    tag: str,
    remote: str = "origin",
    dry_run: bool = False,
    push: bool = False,
    allow_branch: bool = False,
    max_stamp_age: int = DEFAULT_MAX_STAMP_AGE,
) -> int:
    if not TAG_RE.match(tag):
        return _fail(
            f"tag '{tag}' is not valid 'vX.Y.Z' semver.",
            "Pass a strict semver tag such as '--tag v0.1.0'.",
        )

    git_dir_proc = _git(root, "rev-parse", "--git-dir")
    if git_dir_proc.returncode != 0 or not git_dir_proc.stdout.strip():
        return _fail(
            f"'{root}' is not a git repository.",
            "Run scripts/tag_release.py from inside a git clone of camp-cite-lean.",
        )

    branch_proc = _git(root, "rev-parse", "--abbrev-ref", "HEAD")
    branch = branch_proc.stdout.strip() if branch_proc.returncode == 0 else ""
    if not allow_branch and branch != "main":
        return _fail(
            f"refusing to tag from branch '{branch or 'detached HEAD'}' (releases must be tagged on 'main').",
            "Merge your PR into 'main', run 'git checkout main && python3 scripts/run_gates.py', then retry.",
        )

    status_proc = _git(root, "status", "--porcelain")
    if status_proc.returncode != 0 or status_proc.stdout.strip():
        return _fail(
            "refusing to tag with a dirty working tree.",
            "Commit or clean all local changes, re-run 'python3 scripts/run_gates.py', and retry.",
        )

    check_cmd = [
        sys.executable,
        str(SCRIPT_DIR / "check_release_version.py"),
        "--root",
        str(root),
        "--tag",
        tag,
        "--check-stamp",
        "--max-stamp-age",
        str(max_stamp_age),
    ]
    check_proc = subprocess.run(check_cmd, cwd=root, capture_output=True, text=True, check=False)
    if check_proc.stdout.strip():
        print(check_proc.stdout.strip())
    if check_proc.stderr.strip():
        print(check_proc.stderr.strip(), file=sys.stderr)
    if check_proc.returncode != 0:
        return _fail(
            "release version or gate-stamp verification failed.",
            f"Resolve the check_release_version.py violations above, run 'python3 scripts/run_gates.py', and retry '--tag {tag}'.",
        )

    if _git(root, "rev-parse", "--verify", "--quiet", f"refs/tags/{tag}").returncode == 0:
        return _fail(
            f"tag '{tag}' already exists locally.",
            "Bump lakefile.toml and CHANGELOG.md for the next release instead of reusing an existing tag.",
        )

    has_remote = _git(root, "remote", "get-url", remote).returncode == 0
    if has_remote:
        remote_check = _git(root, "ls-remote", "--exit-code", "--tags", remote, f"refs/tags/{tag}")
        if remote_check.returncode == 0:
            return _fail(
                f"tag '{tag}' already exists on remote '{remote}'.",
                "Never overwrite a published tag; bump to the next semver release instead.",
            )
        if remote_check.returncode != 2:
            detail = (remote_check.stderr or remote_check.stdout).strip()
            return _fail(
                f"could not query remote '{remote}' for existing tags: {detail}",
                f"Verify network/auth access to remote '{remote}' and retry.",
            )
    elif push:
        return _fail(
            f"remote '{remote}' is not configured; cannot push tag '{tag}'.",
            f"Configure remote '{remote}' or run without '--push'.",
        )

    head_sha = _git(root, "rev-parse", "HEAD").stdout.strip()
    tag_msg = f"Release {tag}"
    if dry_run:
        print(f"tag_release: DRY RUN PASS (ready to tag {tag} on {branch} @ {head_sha[:12]})")
        print(f'Would run: git tag -a {tag} -m "{tag_msg}"')
        if push:
            print(f"Would run: git push {remote} refs/tags/{tag}")
        return 0

    tag_proc = _git(root, "tag", "-a", tag, "-m", tag_msg)
    if tag_proc.returncode != 0:
        return _fail(
            f"git tag failed: {tag_proc.stderr.strip()}",
            "Inspect git configuration and retry.",
        )

    if push:
        push_proc = _git(root, "push", remote, f"refs/tags/{tag}")
        if push_proc.returncode != 0:
            return _fail(
                f"created local tag '{tag}', but git push failed: {push_proc.stderr.strip()}",
                f"Inspect remote access and push manually via 'git push {remote} refs/tags/{tag}'.",
            )
        print(f"tag_release: PASS (created and pushed annotated tag {tag} on {head_sha[:12]} to {remote})")
        return 0

    print(
        f"tag_release: PASS (created local annotated tag {tag} on {head_sha[:12]}; "
        f"not pushed — pass --push or run 'git push {remote} refs/tags/{tag}' when ready)"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True, help="Annotated release tag in vX.Y.Z format.")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--remote", default="origin")
    parser.add_argument("--dry-run", action="store_true", help="Verify all preconditions without creating a tag.")
    parser.add_argument("--push", action="store_true", help="Explicitly push the annotated tag to the remote.")
    parser.add_argument(
        "--allow-branch",
        action="store_true",
        help="Opt-in override allowing tagging outside 'main' (for isolated tests only).",
    )
    parser.add_argument("--max-stamp-age", type=int, default=DEFAULT_MAX_STAMP_AGE)
    args = parser.parse_args(argv)
    return create_release_tag(
        root=args.root.resolve(),
        tag=args.tag,
        remote=args.remote,
        dry_run=args.dry_run,
        push=args.push,
        allow_branch=args.allow_branch,
        max_stamp_age=args.max_stamp_age,
    )


if __name__ == "__main__":
    raise SystemExit(main())
