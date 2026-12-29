#!/usr/bin/env python3
"""Unit and negative mutation-killing tests for Stage 3 release gates and tagging."""

from __future__ import annotations

import json
import os
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_release_version as crv  # noqa: E402
import check_wire_contract  # noqa: E402
import run_gates  # noqa: E402
import run_local_oracle  # noqa: E402
import tag_release  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(f"git {' '.join(args)} failed: {proc.stderr}")
    return proc


def _init_release_repo(
    root: Path,
    version: str = "0.1.0",
    changelog_heading: str = "## 0.1.0 - 2026-12-28",
    with_remote: bool = False,
) -> tuple[Path, Path | None]:
    repo = root / "repo"
    repo.mkdir(parents=True)
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "Test User")
    _git(repo, "config", "user.email", "test@example.org")

    (repo / "lakefile.toml").write_text(
        f'name = "camp-cite-lean"\nversion = "{version}"\n',
        encoding="utf-8",
    )
    (repo / "CHANGELOG.md").write_text(
        f"# Changelog\n\n## Unreleased\n\n{changelog_heading}\n\n### Added\n\n- Initial release.\n",
        encoding="utf-8",
    )
    contracts = repo / "contracts"
    contracts.mkdir()
    (contracts / "ctr13-wire-schema.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    (contracts / "apa7-wire-schema.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    (contracts / "harvard-au-wire-schema.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    (contracts / "ctr13-traceability.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    (contracts / "apa7-traceability.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    (contracts / "harvard-au-traceability.json").write_text('{"schemaVersion": 1}\n', encoding="utf-8")
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", "Initial release state")

    bare: Path | None = None
    if with_remote:
        bare = root / "origin.git"
        bare.mkdir()
        _git(bare, "init", "--bare")
        _git(repo, "remote", "add", "origin", str(bare))
        _git(repo, "push", "-u", "origin", "main")
    return repo, bare


def _write_stamp(
    repo: Path,
    *,
    commit_sha: str | None = None,
    age_seconds: int = 0,
    clean_tree: bool = True,
    mode: int = 0o600,
    python_version: str | None = None,
    lean_version: str | None = None,
) -> Path:
    git_dir = crv.resolve_git_dir(repo)
    assert git_dir is not None
    head = commit_sha or _git(repo, "rev-parse", "HEAD").stdout.strip()
    lean = lean_version if lean_version is not None else (crv.detect_lean_version(repo) or "Lean (version 4.37.1)")
    payload = {
        "schemaVersion": 1,
        "commitSha": head,
        "generatedAtEpoch": int(time.time()) - age_seconds,
        "generatedAtUtc": "2026-12-28T13:00:00Z",
        "cleanTree": clean_tree,
        "leanVersion": lean,
        "pythonVersion": python_version or crv.detect_python_version(),
        "gatesPassed": 12,
        "auditSummary": "AuditAxioms: PASS",
    }
    stamp = git_dir / "gate-stamp.json"
    stamp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if os.name == "posix":
        os.chmod(stamp, mode)
    return stamp


class TestCheckReleaseVersion(unittest.TestCase):
    def test_passes_on_real_repo(self) -> None:
        errors, summary = crv.check_release(ROOT)
        self.assertEqual(errors, [], f"Real repo failed Gate 10: {errors}")
        self.assertIn("version ", summary)

    def test_passes_full_validation_with_tag_and_stamp(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp))
            _write_stamp(repo)
            _git(repo, "tag", "-a", "v0.1.0", "-m", "Release v0.1.0")
            errors, summary = crv.check_release(
                repo, tag="v0.1.0", verify_tag=True, check_stamp=True
            )
            self.assertEqual(errors, [], errors)
            self.assertIn("git-tag=verified", summary)
            self.assertIn("gate-stamp=fresh+0600", summary)

    def test_rejects_version_mismatch_and_bad_tag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(
                Path(tmp), version="0.1.0", changelog_heading="## 0.2.0 - 2026-12-28"
            )
            errors, _ = crv.check_release(repo, tag="0.1.0")
            joined = "\n".join(errors)
            self.assertIn("version mismatch", joined)
            self.assertIn("must match 'vX.Y.Z'", joined)

            errors2, _ = crv.check_release(repo, tag="v0.9.9")
            self.assertIn("does not match lakefile.toml version", "\n".join(errors2))

    def test_rejects_missing_or_invalid_changelog_date(self) -> None:
        for heading, expected in (
            ("## 0.1.0", "must match '## X.Y.Z - YYYY-MM-DD'"),
            ("## 0.1.0 - 2026-02-30", "invalid ISO date"),
        ):
            with self.subTest(heading=heading), tempfile.TemporaryDirectory() as tmp:
                repo, _ = _init_release_repo(Path(tmp), changelog_heading=heading)
                errors, _ = crv.check_release(repo)
                self.assertIn(expected, "\n".join(errors))

    def test_rejects_corrupt_contract_json_and_bad_schema_version(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp))
            (repo / "contracts" / "ctr13-wire-schema.json").write_text("{bad json", encoding="utf-8")
            (repo / "contracts" / "harvard-au-wire-schema.json").write_text("{bad json", encoding="utf-8")
            (repo / "contracts" / "ctr13-traceability.json").write_text(
                '{"schemaVersion": true}\n', encoding="utf-8"
            )
            errors, _ = crv.check_release(repo)
            joined = "\n".join(errors)
            self.assertIn("ctr13-wire-schema.json is not valid JSON", joined)
            self.assertIn("harvard-au-wire-schema.json is not valid JSON", joined)
            self.assertIn("positive integer 'schemaVersion'", joined)
            (repo / "contracts" / "harvard-au-wire-schema.json").unlink()
            (repo / "contracts" / "harvard-au-traceability.json").unlink()
            errors_missing, _ = crv.check_release(repo)
            self.assertIn("contracts/harvard-au-wire-schema.json is missing.", errors_missing)
            self.assertIn("contracts/harvard-au-traceability.json is missing.", errors_missing)

    def test_rejects_lightweight_tag_and_non_main_tag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp))
            _git(repo, "tag", "v0.1.0")
            errors, _ = crv.check_release(repo, tag="v0.1.0", verify_tag=True)
            self.assertIn("annotated tag", "\n".join(errors))

            _git(repo, "tag", "-d", "v0.1.0")
            _git(repo, "checkout", "-b", "feature/unmerged")
            (repo / "extra.txt").write_text("side branch\n", encoding="utf-8")
            _git(repo, "add", "extra.txt")
            _git(repo, "commit", "-m", "Side commit")
            _git(repo, "tag", "-a", "v0.1.0", "-m", "Release v0.1.0")
            errors2, _ = crv.check_release(repo, tag="v0.1.0", verify_tag=True)
            self.assertIn("not an ancestor of refs/heads/main", "\n".join(errors2))

    def test_rejects_bad_gate_stamps(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp))
            # Missing stamp
            errors, _ = crv.check_release(repo, check_stamp=True)
            self.assertIn("missing gate stamp", "\n".join(errors))

            # Stale stamp
            _write_stamp(repo, age_seconds=4000)
            errors, _ = crv.check_release(repo, check_stamp=True)
            self.assertIn("stale", "\n".join(errors))

            # Wrong commit SHA
            _write_stamp(repo, commit_sha="0" * 40)
            errors, _ = crv.check_release(repo, check_stamp=True)
            self.assertIn("does not match HEAD", "\n".join(errors))

            # Dirty tree recorded in stamp
            _write_stamp(repo, clean_tree=False)
            errors, _ = crv.check_release(repo, check_stamp=True)
            self.assertIn("dirty working tree", "\n".join(errors))

            # World-readable mode on POSIX
            if os.name == "posix":
                _write_stamp(repo, mode=0o644)
                errors, _ = crv.check_release(repo, check_stamp=True)
                self.assertIn("required mode is 0600", "\n".join(errors))

            # Dirty actual working tree even if stamp claims cleanTree=true
            _write_stamp(repo, clean_tree=True)
            (repo / "untracked.txt").write_text("dirty\n", encoding="utf-8")
            errors, _ = crv.check_release(repo, check_stamp=True)
            self.assertIn("working tree is dirty", "\n".join(errors))
            (repo / "untracked.txt").unlink()

            # Unknown or empty leanVersion fails closed
            for bad_lean in ("unknown", "UNKNOWN", ""):
                with self.subTest(bad_lean=bad_lean):
                    _write_stamp(repo, lean_version=bad_lean)
                    errors, _ = crv.check_release(repo, check_stamp=True)
                    self.assertIn("missing valid 'leanVersion'", "\n".join(errors))

            # Unavailable current lean --version fails closed
            _write_stamp(repo)
            with mock.patch.object(crv, "detect_lean_version", return_value=None):
                errors, _ = crv.check_release(repo, check_stamp=True)
                self.assertIn("cannot determine current Lean version", "\n".join(errors))

    def test_parse_lakefile_version_with_tomllib(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp))
            lf = repo / "lakefile.toml"

            # Valid top-level version with inline comment and ignored section version
            lf.write_text(
                '# comment\nname = "camp-cite-lean"\nversion = "0.1.0" # current\n\n[leanOptions]\nversion = "9.9.9"\n',
                encoding="utf-8",
            )
            self.assertEqual(crv.parse_lakefile_version(repo), ("0.1.0", []))

            # Single-quoted literal string
            lf.write_text("version = '0.1.0'\n", encoding="utf-8")
            self.assertEqual(crv.parse_lakefile_version(repo), ("0.1.0", []))

            # Reject malformed TOML, duplicate keys, missing, and non-semver version
            for body, expected in (
                ('version = "0.1.0"\nversion = "0.1.0"\n', "failed to parse"),
                ('version = "0.1.0" trailing\n', "failed to parse"),
                ('version = "0.1.0\n', "failed to parse"),
                ('version = 123\n', "must be valid X.Y.Z semver"),
                ('version = "0.1"\n', "must be valid X.Y.Z semver"),
                ('[leanOptions]\nversion = "0.1.0"\n', "must be valid X.Y.Z semver"),
            ):
                with self.subTest(body=body):
                    lf.write_text(body, encoding="utf-8")
                    ver, errs = crv.parse_lakefile_version(repo)
                    self.assertIsNone(ver)
                    self.assertIn(expected, "\n".join(errs))


class TestTagReleaseAndStampWriter(unittest.TestCase):
    def test_refuses_dirty_tree_non_main_and_bad_stamp(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, _ = _init_release_repo(Path(tmp), with_remote=True)
            _write_stamp(repo)

            # Non-main branch refused
            _git(repo, "checkout", "-b", "release/test")
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)

            # Back on main, dirty tree refused
            _git(repo, "checkout", "main")
            (repo / "dirty.txt").write_text("x\n", encoding="utf-8")
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)
            (repo / "dirty.txt").unlink()

            # Stale stamp refused
            _write_stamp(repo, age_seconds=7200)
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)

            # Bad permissions refused on POSIX
            if os.name == "posix":
                _write_stamp(repo, mode=0o644)
                self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)

    def test_dry_run_real_annotated_tag_and_duplicate_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, bare = _init_release_repo(Path(tmp), with_remote=True)
            assert bare is not None
            _write_stamp(repo)

            # Dry-run succeeds and creates no tag
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 0)
            self.assertNotEqual(
                subprocess.run(
                    ["git", "-C", str(repo), "rev-parse", "--verify", "--quiet", "refs/tags/v0.1.0"],
                    check=False,
                ).returncode,
                0,
            )

            # Real run creates annotated tag locally and does NOT push
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=False), 0)
            self.assertEqual(_git(repo, "cat-file", "-t", "refs/tags/v0.1.0").stdout.strip(), "tag")
            remote_tags = _git(bare, "tag").stdout.strip()
            self.assertEqual(remote_tags, "")

            # Duplicate local tag rejected
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)

            # Duplicate remote tag rejected even after deleting local tag
            _git(repo, "push", "origin", "refs/tags/v0.1.0")
            _git(repo, "tag", "-d", "v0.1.0")
            self.assertEqual(tag_release.create_release_tag(repo, "v0.1.0", dry_run=True), 1)

    def test_write_gate_stamp_mode_and_non_git_noop(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            non_git = Path(tmp) / "exported-tarball"
            non_git.mkdir()
            self.assertIsNone(run_gates.write_gate_stamp(non_git, 12, "AuditAxioms: PASS"))

            repo, _ = _init_release_repo(Path(tmp))
            stamp = run_gates.write_gate_stamp(repo, 12, "AuditAxioms: PASS")
            self.assertIsNotNone(stamp)
            assert stamp is not None
            self.assertTrue(stamp.is_file())
            if os.name == "posix":
                self.assertEqual(stat.S_IMODE(stamp.stat().st_mode), 0o600)
            errors, _ = crv.check_release(repo, tag="v0.1.0", check_stamp=True)
            self.assertEqual(errors, [], errors)

            # Fail closed when lean --version cannot be determined
            with mock.patch.object(run_gates, "_detect_lean_version", return_value=None):
                with self.assertRaises(RuntimeError):
                    run_gates.write_gate_stamp(repo, 12, "AuditAxioms: PASS")

    def test_requires_python_312_plus(self) -> None:
        for old in ((3, 9, 6), (3, 11, 9)):
            with self.subTest(version=old):
                ok, msg = run_gates.check_python_version(old)
                self.assertFalse(ok)
                self.assertIn("requires Python 3.12+", msg)
                self.assertIn("uv run --no-project python", msg)
        for supported in ((3, 12, 0), (3, 13, 1), (3, 15, 2)):
            with self.subTest(version=supported):
                ok, msg = run_gates.check_python_version(supported)
                self.assertTrue(ok)
                self.assertEqual(msg, "")

    def test_cli_subprocess_calls_specify_utf8_encoding(self) -> None:
        fake_stdout = '{"verdict":"ready","bibliography":[{"recordId":"r1","plain":"pp. 1\u20132"}]}\n'
        fake_proc = subprocess.CompletedProcess(["cli"], 0, stdout=fake_stdout, stderr="")

        with mock.patch.object(check_wire_contract.subprocess, "run", return_value=fake_proc) as run_mock:
            check_wire_contract.run_cli(Path("camp-cite-cli"), "{}")
        self.assertEqual(run_mock.call_count, 1)
        self.assertEqual(run_mock.call_args.kwargs.get("encoding"), "utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cli_bin = root / "camp-cite-cli"
            cli_bin.write_text("", encoding="utf-8")
            cases_path = root / "cases.json"
            cases_path.write_text(
                json.dumps({
                    "cases": [{
                        "id": "c1",
                        "section": "s1",
                        "input": {},
                        "expectedBibliography": {"r1": "pp. 1\u20132"},
                    }]
                }),
                encoding="utf-8",
            )
            out_path = root / "att.json"
            seen_cli_kwargs: list[dict[str, object]] = []

            def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
                if cmd == [str(cli_bin)]:
                    seen_cli_kwargs.append(kwargs)
                    return fake_proc
                return subprocess.CompletedProcess(cmd, 0, stdout="deadbeef\n", stderr="")

            with mock.patch.object(run_local_oracle.subprocess, "run", side_effect=fake_run):
                rc, _ = run_local_oracle.run_oracle(root, cases_path, out_path, cli_bin)
            self.assertEqual(rc, 0)
            self.assertEqual(len(seen_cli_kwargs), 1)
            self.assertEqual(seen_cli_kwargs[0].get("encoding"), "utf-8")


if __name__ == "__main__":
    unittest.main()
