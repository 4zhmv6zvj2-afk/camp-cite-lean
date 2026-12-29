#!/usr/bin/env python3
"""Unit tests for relative and out-of-root --out paths in scripts/run_local_oracle.py."""

from __future__ import annotations

import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import run_local_oracle  # noqa: E402


class TestRunLocalOracleOutPath(unittest.TestCase):
    def _write_fixture(self, root: Path) -> tuple[Path, Path]:
        cases_path = root / "local-oracle" / "cases.json"
        cases_path.parent.mkdir(parents=True, exist_ok=True)
        cases_path.write_text(json.dumps({"cases": []}), encoding="utf-8")
        cli_bin = root / "fake-cli"
        cli_bin.write_text("", encoding="utf-8")
        return cases_path, cli_bin

    def _run_main(self, cwd: Path, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        clean_env = {k: v for k, v in os.environ.items() if k not in {"CI", "GITHUB_ACTIONS", "BUILDKITE", "GITLAB_CI", "CIRCLECI"}}
        prev_cwd = Path.cwd()
        try:
            os.chdir(cwd)
            with (
                mock.patch.dict(os.environ, clean_env, clear=True),
                mock.patch.object(run_local_oracle, "run_oracle", return_value=(0, {
                    "edition": "Synthetic",
                    "commitSha": "deadbeef",
                    "passedCases": 1,
                    "totalCases": 1,
                    "passRate": "100.0%",
                    "sectionsCovered": {"s1": {"passed": 1, "total": 1}},
                    "summarySha256": "0" * 64,
                    "failedCaseIds": [],
                })),
                redirect_stdout(buf),
            ):
                rc = run_local_oracle.main(argv)
        finally:
            os.chdir(prev_cwd)
        return rc, buf.getvalue()

    def test_relative_out_path_inside_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            cases_path, cli_bin = self._write_fixture(root)
            rc, out = self._run_main(
                root,
                ["--root", str(root), "--cases", str(cases_path), "--cli", str(cli_bin), "--out", "local-oracle/out.json"],
            )
            self.assertEqual(rc, 0)
            self.assertIn("- Attestation written to: local-oracle/out.json (gitignored)", out)

    def test_relative_and_absolute_out_path_outside_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / "repo"
            outside = base / "outside"
            root.mkdir()
            outside.mkdir()
            cases_path, cli_bin = self._write_fixture(root)

            rc_rel, out_rel = self._run_main(
                outside,
                ["--root", str(root), "--cases", str(cases_path), "--cli", str(cli_bin), "--out", "att.json"],
            )
            self.assertEqual(rc_rel, 0)
            self.assertIn("- Attestation written to: att.json (gitignored)", out_rel)

            abs_out = outside / "abs-att.json"
            rc_abs, out_abs = self._run_main(
                root,
                ["--root", str(root), "--cases", str(cases_path), "--cli", str(cli_bin), "--out", str(abs_out)],
            )
            self.assertEqual(rc_abs, 0)
            self.assertIn(f"- Attestation written to: {abs_out.as_posix()} (gitignored)", out_abs)


if __name__ == "__main__":
    unittest.main()
