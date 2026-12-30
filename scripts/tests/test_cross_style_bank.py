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


def _make_stub_cli(path: Path, body: str | None = None) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    default_body = (
        "req = json.loads(sys.stdin.read())\n"
        "style = req.get('style', 'harvard_ctr')\n"
        "bib = []\n"
        "for r in req.get('records', []):\n"
        "    title = ' '.join(t['text'] for t in r.get('title', []))\n"
        "    txt = f'[{style}] {title}'\n"
        "    bib.append({'recordId': r['id'], 'plain': txt, 'runs': [{'style': 'italic', 'text': title}, {'style': 'plain', 'text': txt}]})\n"
        "cls = [{'id': c['id'], 'plain': f'({style})', 'runs': [{'style': 'plain', 'text': f'({style})'}]} for c in req.get('clusters', [])]\n"
        "print(json.dumps({'verdict': 'ready', 'bibliography': bib, 'renderedClusters': cls, 'diagnostics': []}))\n"
    )
    path.write_text(f"#!{sys.executable}\nimport json, sys\n{body or default_body}", encoding="utf-8")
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
                    "harvard_ctr": {"section": "G1.1", "expectedVerdict": "ready", "bibSubstrings": [title_word], "inTextSubstrings": ["harvard_ctr"], "expectedItalics": [title_word]},
                    "apa7": {"section": "10.2", "expectedVerdict": "ready", "bibSubstrings": [title_word], "inTextSubstrings": ["apa7"], "expectedItalics": [title_word]},
                    "harvard_au": {"unsupported": True, "reason": "synthetic unsupported test case"},
                },
            }
        ],
    }
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def _run_main(argv: list[str], env: dict[str, str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.dict(os.environ, env, clear=True):
        with redirect_stdout(out), redirect_stderr(err):
            rc = csb.main(argv)
    return rc, out.getvalue(), err.getvalue()


class TestCrossStyleBankRunner(unittest.TestCase):
    def test_ci_refusals_across_flags_env_values_and_bank_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            local_dir = root / "local-oracle" / "cross-style"
            (local_dir / "ctr13").mkdir(parents=True)
            cli = _make_stub_cli(root / "cli")
            clean_root = root / "clean"
            clean_bank = clean_root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(clean_bank, "pub_2")
            clean_local_bank = clean_root / "local-oracle" / "secret.json"
            _write_card_bank(clean_local_bank, "sec_2", "SECRET_BANK")
            base = ["--root", str(root), "--bank", str(bank), "--cli", str(cli)]
            cases = [
                ("explicit_local_ci", [*base, "--local-dir", str(local_dir)], {"CI": "true"}),
                ("explicit_local_gha", [*base, "--local-dir", str(local_dir)], {"GITHUB_ACTIONS": "true"}),
                ("default_local_gha", base, {"GITHUB_ACTIONS": "true"}),
                ("default_local_ci_1", base, {"CI": "1"}),
                ("default_local_ci_yes", base, {"CI": "yes"}),
                ("bank_in_local_oracle", ["--root", str(clean_root), "--bank", str(clean_local_bank), "--cli", str(cli)], {"CI": "true"}),
                ("bank_in_local_refs", ["--root", str(clean_root), "--bank", str(clean_root / "local-references" / "secret.json"), "--cli", str(cli)], {"CI": "true"}),
            ]
            for label, argv, env in cases:
                with self.subTest(case=label):
                    rc, _, err = _run_main(argv, env)
                    self.assertEqual(rc, 2, err)
                    self.assertIn("REFUSED", err)
            rc, _, err = _run_main(["--root", str(clean_root), "--bank", str(clean_bank), "--cli", str(cli), "--write-attestation"], {"CI": "true"})
            self.assertEqual(rc, 2, err)
            self.assertIn("REFUSED", err)

    def test_rejects_traversal_and_symlinks_everywhere(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            cli = _make_stub_cli(root / "cli")
            outside = root / "outside"
            (outside / "nested").mkdir(parents=True)
            secret_file = outside / "secret.json"
            _write_card_bank(secret_file, "sec_1", "SECRET_HANDBOOK_SENTINEL")
            link_mid = root / "link-mid"
            link_mid.symlink_to(outside)
            link_bank = root / "link-bank.json"
            link_bank.symlink_to(bank)
            link_att = root / "link-att.json"
            link_att.symlink_to(outside / "att.json")
            local_dir = root / "local-oracle" / "cross-style"
            (local_dir / "ctr13").mkdir(parents=True)
            base = ["--root", str(root), "--bank", str(bank), "--cli", str(cli)]
            cases = [
                ("local_traversal", [*base, "--local-dir", str(root / "a" / ".." / "outside")], ".."),
                ("local_leaf_symlink", [*base, "--local-dir", str(link_mid)], "symlink"),
                ("local_ancestor_symlink", [*base, "--local-dir", str(link_mid / "nested")], "symlink"),
                ("bank_traversal", ["--root", str(root), "--bank", str(root / "Tests" / ".." / "Tests" / "CrossStyleSyntheticBank.json"), "--cli", str(cli)], ".."),
                ("bank_symlink", ["--root", str(root), "--bank", str(link_bank), "--cli", str(cli)], "symlink"),
                ("bank_ancestor_symlink", ["--root", str(root), "--bank", str(link_mid / "secret.json"), "--cli", str(cli)], "symlink"),
                ("att_traversal", [*base, "--write-attestation", "--attestation-out", str(root / "a" / ".." / "att.json")], ".."),
                ("att_leaf_symlink", [*base, "--write-attestation", "--attestation-out", str(link_att)], "symlink"),
                ("att_ancestor_symlink", [*base, "--write-attestation", "--attestation-out", str(link_mid / "att.json")], "symlink"),
            ]
            for label, argv, needle in cases:
                with self.subTest(case=label):
                    rc, _, err = _run_main(argv, {})
                    self.assertEqual(rc, 2, err)
                    self.assertIn(needle, err.lower())
            non_json_link = local_dir / "ctr13" / "notes.txt"
            non_json_link.symlink_to(secret_file)
            rc, _, err = _run_main([*base, "--local-dir", str(local_dir)], {})
            self.assertEqual(rc, 2)
            self.assertIn("symlink", err.lower())
            non_json_link.unlink()
            json_link = local_dir / "ctr13" / "case.json"
            json_link.symlink_to(secret_file)
            rc, _, err = _run_main([*base, "--local-dir", str(local_dir)], {})
            self.assertEqual(rc, 2)
            self.assertIn("symlink", err.lower())
            json_link.unlink()
            (local_dir / "apa7").symlink_to(outside)
            rc, _, err = _run_main([*base, "--local-dir", str(local_dir)], {})
            self.assertEqual(rc, 2)
            self.assertIn("symlink", err.lower())

    def test_distinct_labels_redaction_and_attestation_mode_tightening(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1", "PublicTitle")
            local_dir = root / "local-oracle" / "cross-style"
            s_off, s_hum = "OFFICIAL_SENTINEL_NEVER_ECHO", "HUMAN_SENTINEL_NEVER_ECHO"
            (local_dir / "ctr13").mkdir(parents=True)
            (local_dir / "ctr13" / "guide.json").write_text(
                json.dumps({"cases": [{"id": "off_1", "section": "G1.1", "input": {"schemaVersion": 1, "records": [{"id": "r1", "section": "G1.1", "title": [{"kind": "plainWord", "text": s_off}]}], "clusters": []}, "expectedVerdict": "ready", "expectedBibliography": {"r1": "MISMATCH_" + s_off}}]}),
                encoding="utf-8",
            )
            _write_card_bank(local_dir / "cross-style-human" / "agreed.json", "hum_1", s_hum)
            att_path = root / "local-oracle" / "cross-style-attestation.json"
            att_path.parent.mkdir(parents=True, exist_ok=True)
            att_path.write_text("stale\n", encoding="utf-8")
            att_path.chmod(0o644)
            cli = _make_stub_cli(root / "cli")
            rc, text, err = _run_main(["--root", str(root), "--bank", str(bank), "--local-dir", str(local_dir), "--cli", str(cli), "--write-attestation"], {})
            self.assertEqual(rc, 1)
            for label in ("public synthetic cross-style bank", "official guide", "human-verified (not from official guide)"):
                self.assertIn(label, text)
            self.assertNotIn(s_off, text + err)
            self.assertNotIn(s_hum, text + err)
            self.assertEqual(stat.S_IMODE(att_path.stat().st_mode), 0o600)
            att_raw = att_path.read_text(encoding="utf-8")
            self.assertNotIn(s_off, att_raw)
            self.assertNotIn(s_hum, att_raw)
            labels = {b["label"] for b in json.loads(att_raw)["buckets"].values()}
            self.assertEqual(
                labels,
                {
                    "public synthetic cross-style bank",
                    "official guide",
                    "human-verified (not from official guide)",
                },
            )

    def test_verdict_and_malformed_json_redaction_and_cli_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "Tests" / "CrossStyleSyntheticBank.json"
            _write_card_bank(bank, "pub_1")
            s_verdict, s_bad, s_err = "SECRET_VERDICT_LEAK", "SECRET_JSON_LEAK", "SECRET_STDERR_LEAK"
            fixed_msg = "run_cross_style_bank: REFUSED - malformed bank schema or invalid JSON."
            cli_v = _make_stub_cli(root / "cli_v", f"print(json.dumps({{'verdict': '{s_verdict}', 'bibliography': [], 'renderedClusters': [], 'diagnostics': []}}))\n")
            rc, out, err = _run_main(["--root", str(root), "--bank", str(bank), "--cli", str(cli_v)], {})
            self.assertEqual(rc, 1)
            self.assertIn("verdict_mismatch", out)
            self.assertNotIn(s_verdict, out + err)

            cli_env = _make_stub_cli(
                root / "cli_env",
                "import os\nsys.exit(9) if (set(os.environ) - {'__CF_USER_TEXT_ENCODING', 'LC_CTYPE'}) else None\n"
                "req = json.loads(sys.stdin.read())\n"
                "print(json.dumps({'verdict': 'ready', 'bibliography': [{'recordId': req['records'][0]['id'], 'plain': 'Synthetic', 'runs': [{'style': 'italic', 'text': 'Synthetic'}]}], 'renderedClusters': [{'id': 'c1', 'plain': req['style'], 'runs': [{'style': 'plain', 'text': req['style']}]}], 'diagnostics': []}))\n",
            )
            rc, out, err = _run_main(["--root", str(root), "--bank", str(bank), "--cli", str(cli_env)], {"TEST_SECRET_CANARY": "leak"})
            self.assertEqual(rc, 0, out + err)

            cli_big = _make_stub_cli(root / "cli_big", f"sys.stderr.write('{s_err}\\n')\nsys.stdout.write('x' * (2 * 1024 * 1024 + 64))\n")
            rc, out, err = _run_main(["--root", str(root), "--bank", str(bank), "--cli", str(cli_big)], {})
            self.assertEqual(rc, 1)
            self.assertIn("cli_output_too_large", out)
            self.assertNotIn(s_err, out + err)

            bad_local = root / "local-oracle" / "cross-style"
            bad_file = bad_local / "ctr13" / "bad.json"
            bad_file.parent.mkdir(parents=True)
            cli = _make_stub_cli(root / "cli")
            for label, payload in (
                ("bad_json", ("{" + s_bad).encode("utf-8")),
                ("bad_utf8", b"\xff\xfe" + s_bad.encode("utf-8")),
                ("bad_schema", json.dumps({"cases": [{"id": "c1", "input": s_bad}]}).encode("utf-8")),
            ):
                with self.subTest(case=label):
                    bad_file.write_bytes(payload)
                    rc, out, err = _run_main(["--root", str(root), "--bank", str(bank), "--local-dir", str(bad_local), "--cli", str(cli)], {})
                    self.assertEqual(rc, 2)
                    self.assertEqual(err.strip(), fixed_msg)
                    self.assertNotIn(s_bad, out + err)
                    self.assertNotIn("bad.json", out + err)

            bad_file.write_bytes(b" " * (8 * 1024 * 1024 + 16))
            rc, out, err = _run_main(["--root", str(root), "--bank", str(bank), "--local-dir", str(bad_local), "--cli", str(cli)], {})
            self.assertEqual(rc, 2)
            self.assertIn("maximum allowed size", err)
            bad_file.unlink()

            for bad_cli in (Path("camp-cite-cli"), root / "a" / ".." / "cli", root, root / "missing"):
                with self.subTest(bad_cli=str(bad_cli)):
                    with self.assertRaises(ValueError):
                        csb.resolve_cli(root, bad_cli)
            non_exec = root / "noexec"
            non_exec.write_text("#!/bin/sh\n", encoding="utf-8")
            non_exec.chmod(0o644)
            with self.assertRaises(ValueError):
                csb.resolve_cli(root, non_exec)

    def test_cli_env_override_and_real_synthetic_bank(self) -> None:
        env_cli = os.environ.get("CAMP_CITE_CLI_PATH", "").strip()
        cli_bin = Path(env_cli) if env_cli else (ROOT / ".lake" / "build" / "bin" / "camp-cite-cli")
        self.assertTrue(cli_bin.is_file(), f"camp-cite-cli binary missing at {cli_bin}; run 'lake build' first")
        bank = ROOT / "Tests" / "CrossStyleSyntheticBank.json"
        self.assertTrue(bank.is_file(), f"CrossStyleSyntheticBank.json missing at {bank}")
        with mock.patch.dict(os.environ, {"CAMP_CITE_CLI_PATH": str(cli_bin)}, clear=False):
            self.assertEqual(csb.resolve_cli(ROOT, None), cli_bin.resolve())
        with tempfile.TemporaryDirectory() as td:
            rc, out, err = _run_main(["--root", td, "--bank", str(bank), "--cli", str(cli_bin)], {"CI": "true"})
        self.assertEqual(rc, 0, out + err)
        self.assertIn("public synthetic cross-style bank", out)


if __name__ == "__main__":
    unittest.main()
