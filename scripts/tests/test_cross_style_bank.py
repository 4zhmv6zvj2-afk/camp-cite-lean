#!/usr/bin/env python3
"""Unit and security tests for scripts/run_cross_style_bank.py."""

from __future__ import annotations

import io
import json
import os
import stat
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import run_cross_style_bank as csb  # noqa: E402


def _make_stub_cli(path: Path) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "#!/usr/bin/env python3\n"
        "import json, sys\n"
        "req = json.loads(sys.stdin.read())\n"
        "style = req.get('style', 'harvard_ctr')\n"
        "recs = req.get('records', [])\n"
        "cls = req.get('clusters', [])\n"
        "bib = []\n"
        "for r in recs:\n"
        "    title = ' '.join(t['text'] for t in r.get('title', []))\n"
        "    txt = f\"[{style}] {title}\"\n"
        "    bib.append({'recordId': r['id'], 'plain': txt, 'runs': [{'style': 'italic', 'text': title}, {'style': 'plain', 'text': txt}]})\n"
        "rendered = []\n"
        "for c in cls:\n"
        "    txt = f\"({style})\"\n"
        "    rendered.append({'id': c['id'], 'plain': txt, 'runs': [{'style': 'plain', 'text': txt}]})\n"
        "print(json.dumps({'verdict': 'ready', 'bibliography': bib, 'renderedClusters': rendered, 'diagnostics': []}))\n",
        encoding="utf-8",
    )
    path.chmod(0o755)
    return path


def _write_card_bank(path: Path, card_id: str, title_word: str = "Synthetic") -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schemaVersion": 1,
        "cards": [
            {
                "id": card_id,
                "category": "books",
                "label": "Sample card",
                "source": {
                    "creators": [{"kind": "person", "surname": "Bramwell", "initials": "N."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": title_word}],
                    "publisher": "Example Press",
                },
                "clusters": [{"id": "c1", "mode": "parenthetical", "items": [{"recordId": card_id}]}],
                "styles": {
                    "harvard_ctr": {
                        "section": "G1.1",
                        "expectedVerdict": "ready",
                        "bibSubstrings": [title_word],
                        "inTextSubstrings": ["harvard_ctr"],
                        "expectedItalics": [title_word],
                    },
                    "apa7": {
                        "section": "10.2",
                        "expectedVerdict": "ready",
                        "bibSubstrings": [title_word],
                        "inTextSubstrings": ["apa7"],
                        "expectedItalics": [title_word],
                    },
                    "harvard_au": {
                        "unsupported": True,
                        "reason": "synthetic unsupported test case",
                    },
                },
            }
        ],
    }
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


class TestCrossStyleBankRunner(unittest.TestCase):
    def test_refuses_local_dir_in_ci(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            local_dir = root / "local-oracle" / "cross-style"
            local_dir.mkdir(parents=True)
            cli = _make_stub_cli(root / "cli")

            for env_key in ("CI", "GITHUB_ACTIONS"):
                with self.subTest(env_key=env_key):
                    err = io.StringIO()
                    with mock.patch.dict(os.environ, {env_key: "true"}, clear=False):
                        with redirect_stderr(err):
                            rc = csb.main(
                                [
                                    "--root",
                                    str(root),
                                    "--bank",
                                    str(bank),
                                    "--local-dir",
                                    str(local_dir),
                                    "--cli",
                                    str(cli),
                                ]
                            )
                    self.assertEqual(rc, 2)
                    self.assertIn("REFUSED", err.getvalue())

    def test_refuses_default_local_dir_and_attestation_in_ci(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            (root / "local-oracle" / "cross-style" / "ctr13").mkdir(parents=True)
            cli = _make_stub_cli(root / "cli")
            err = io.StringIO()
            with mock.patch.dict(os.environ, {"CI": "true"}, clear=False):
                with redirect_stderr(err):
                    rc = csb.main(["--root", str(root), "--bank", str(bank), "--cli", str(cli)])
            self.assertEqual(rc, 2)
            self.assertIn("REFUSED", err.getvalue())

    def test_rejects_traversal_and_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            cli = _make_stub_cli(root / "cli")
            outside = root / "outside"
            outside.mkdir()
            secret_file = outside / "secret.json"
            _write_card_bank(secret_file, "sec_1", title_word="SECRET_HANDBOOK_SENTINEL")

            with mock.patch.dict(os.environ, {}, clear=True):
                err = io.StringIO()
                with redirect_stderr(err):
                    rc = csb.main(
                        [
                            "--root",
                            str(root),
                            "--bank",
                            str(bank),
                            "--local-dir",
                            str(root / "a" / ".." / "outside"),
                            "--cli",
                            str(cli),
                        ]
                    )
                self.assertEqual(rc, 2)
                self.assertIn("..", err.getvalue())

                link_dir = root / "link-local"
                link_dir.symlink_to(outside)
                err = io.StringIO()
                with redirect_stderr(err):
                    rc = csb.main(
                        [
                            "--root",
                            str(root),
                            "--bank",
                            str(bank),
                            "--local-dir",
                            str(link_dir),
                            "--cli",
                            str(cli),
                        ]
                    )
                self.assertEqual(rc, 2)
                self.assertIn("symlink", err.getvalue().lower())

                local_dir = root / "local-oracle" / "cross-style"
                (local_dir / "ctr13").mkdir(parents=True)
                (local_dir / "ctr13" / "case.json").symlink_to(secret_file)
                err = io.StringIO()
                with redirect_stderr(err):
                    rc = csb.main(
                        [
                            "--root",
                            str(root),
                            "--bank",
                            str(bank),
                            "--local-dir",
                            str(local_dir),
                            "--cli",
                            str(cli),
                        ]
                    )
                self.assertEqual(rc, 2)
                self.assertIn("symlink", err.getvalue().lower())

                (local_dir / "ctr13" / "case.json").unlink()
                (local_dir / "apa7").symlink_to(outside)
                err = io.StringIO()
                with redirect_stderr(err):
                    rc = csb.main(
                        [
                            "--root",
                            str(root),
                            "--bank",
                            str(bank),
                            "--local-dir",
                            str(local_dir),
                            "--cli",
                            str(cli),
                        ]
                    )
                self.assertEqual(rc, 2)
                self.assertIn("symlink", err.getvalue().lower())

    def test_distinct_bucket_labels_redaction_and_attestation_mode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1", title_word="PublicTitle")
            local_dir = root / "local-oracle" / "cross-style"
            sentinel_official = "OFFICIAL_SENTINEL_NEVER_ECHO"
            sentinel_human = "HUMAN_SENTINEL_NEVER_ECHO"
            (local_dir / "ctr13").mkdir(parents=True)
            (local_dir / "ctr13" / "guide.json").write_text(
                json.dumps(
                    {
                        "cases": [
                            {
                                "id": "off_1",
                                "section": "G1.1",
                                "input": {
                                    "schemaVersion": 1,
                                    "records": [
                                        {
                                            "id": "r1",
                                            "section": "G1.1",
                                            "title": [{"kind": "plainWord", "text": sentinel_official}],
                                        }
                                    ],
                                    "clusters": [],
                                },
                                "expectedVerdict": "ready",
                                "expectedBibliography": {"r1": "MISMATCH_" + sentinel_official},
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            _write_card_bank(
                local_dir / "cross-style-human" / "agreed.json",
                "hum_1",
                title_word=sentinel_human,
            )
            cli = _make_stub_cli(root / "cli")
            out = io.StringIO()
            with mock.patch.dict(os.environ, {}, clear=True):
                with redirect_stdout(out):
                    rc = csb.main(
                        [
                            "--root",
                            str(root),
                            "--bank",
                            str(bank),
                            "--local-dir",
                            str(local_dir),
                            "--cli",
                            str(cli),
                            "--write-attestation",
                        ]
                    )
            self.assertEqual(rc, 1)
            text = out.getvalue()
            self.assertIn("public synthetic cross-style bank", text)
            self.assertIn("official guide", text)
            self.assertIn("human-verified (not from official guide)", text)
            self.assertNotIn(sentinel_official, text)
            self.assertNotIn(sentinel_human, text)

            att_path = root / "local-oracle" / "cross-style-attestation.json"
            self.assertTrue(att_path.is_file())
            mode = stat.S_IMODE(att_path.stat().st_mode)
            self.assertEqual(mode, 0o600)
            att_raw = att_path.read_text(encoding="utf-8")
            self.assertNotIn(sentinel_official, att_raw)
            self.assertNotIn(sentinel_human, att_raw)
            att = json.loads(att_raw)
            labels = {b["label"] for b in att["buckets"].values()}
            self.assertEqual(len(labels), 3)
            self.assertIn("human-verified (not from official guide)", labels)

    def test_cli_env_override_and_real_synthetic_bank(self) -> None:
        cli_bin = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"
        if not cli_bin.exists():
            self.skipTest("camp-cite-cli binary not built yet")
        bank = ROOT / "Tests" / "CrossStyleSyntheticBank.json"
        if not bank.exists():
            self.skipTest("CrossStyleSyntheticBank.json not created yet")
        with mock.patch.dict(os.environ, {"CAMP_CITE_CLI_PATH": str(cli_bin)}, clear=False):
            self.assertEqual(csb.resolve_cli(ROOT, None), cli_bin)
        out = io.StringIO()
        with mock.patch.dict(os.environ, {"CI": "true"}, clear=False):
            with redirect_stdout(out):
                rc = csb.main(["--root", str(ROOT), "--bank", str(bank), "--cli", str(cli_bin)])
        self.assertEqual(rc, 0, out.getvalue())
        self.assertIn("public synthetic cross-style bank", out.getvalue())


if __name__ == "__main__":
    unittest.main()
