#!/usr/bin/env python3
"""Security, estimator, and input-validation regression checks for APA 7th CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestApa7SecurityBounds(unittest.TestCase):
    def _run_cli(self, payload: dict, timeout: float = 5.0) -> tuple[subprocess.CompletedProcess[str], float]:
        self.assertTrue(CLI_BIN.is_file(), f"CLI binary missing at {CLI_BIN}; run 'lake build' first")
        raw = json.dumps(payload, ensure_ascii=False)
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(CLI_BIN)],
            input=raw,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout,
            check=False,
        )
        return proc, time.monotonic() - t0

    def test_16kb_repeated_legal_year_markers_fast(self) -> None:
        for label, section, chunk in (
            ("legislation_2000", "11.5", "2000 "),
            ("legislation_sec_paren", "11.5", "s. 2000 ("),
            ("case_2000", "11.4", "2000 "),
            ("case_sec_paren", "11.4", "s. 2000 ("),
        ):
            with self.subTest(case=label):
                cit = (chunk * (16000 // len(chunk)))[:16000]
                payload = {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "leg_perf",
                            "section": section,
                            "title": [{"kind": "plainWord", "text": "Act"}],
                            "legalCitation": cit,
                            "date": {"status": "published", "date": {"year": 2000}},
                        }
                    ],
                    "clusters": [],
                }
                proc, elapsed = self._run_cli(payload, timeout=5.0)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                self.assertEqual(plan.get("verdict"), "ready")
                self.assertLess(elapsed, 2.0, f"{label} took {elapsed:.3f}s (expected < 2.0s)")

    def test_malformed_arxiv_id_emits_diag_and_no_synthesized_url(self) -> None:
        for bad_id in (
            "2401.00001?redirect=https://example.org/#x",
            "https://arxiv.org/abs/https://evil.example",
            "2401.00001/%2e%2e/foo",
            "2401.00001//evil.example",
        ):
            with self.subTest(arxivId=bad_id):
                payload = {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "pre1",
                            "section": "10.8_preprint",
                            "creators": [{"kind": "person", "surname": "Patel", "initials": "R."}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Study"}],
                            "arxivId": bad_id,
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                codes = {d.get("code") for d in plan.get("diagnostics", [])}
                self.assertIn("INVALID_ARXIV_ID", codes)
                bib = plan.get("bibliography", [])
                self.assertEqual(len(bib), 1, f"expected 1 bibliography entry for {bad_id}")
                self.assertIn("Study", bib[0].get("plain", ""))
                self.assertNotIn("arxiv.org", json.dumps(bib))

    def test_large_bib_fields_and_season_rejected_output_too_large(self) -> None:
        bib_payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [
                {
                    "id": f"b{i:02d}",
                    "section": "10.1",
                    "creators": [{"kind": "person", "surname": "Author", "initials": "A."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Paper"}],
                    "containerTitle": "Journal",
                    "volume": "1" * 16000,
                    "issue": "2" * 16000,
                    "supplement": "3" * 16000,
                    "articleNumber": "4" * 16000,
                }
                for i in range(12)
            ],
            "clusters": [],
        }
        season_payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [
                {
                    "id": f"s{i:02d}",
                    "section": "10.1_magazine",
                    "creators": [{"kind": "person", "surname": "Author", "initials": "A."}],
                    "date": {"status": "published", "date": {"year": 2024, "season": "a-" * 8000}},
                    "title": [{"kind": "plainWord", "text": "Issue"}],
                    "containerTitle": "Review",
                }
                for i in range(64)
            ],
            "clusters": [],
        }
        for label, payload in (("bib_fields", bib_payload), ("season_en_dash", season_payload)):
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")

    def test_unicode_format_control_and_dns_bounds_rejected(self) -> None:
        cases = (
            (
                "u206a_in_publisher",
                {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "u1",
                            "section": "10.2",
                            "title": [{"kind": "plainWord", "text": "Book"}],
                            "publisher": "North\u206aPress",
                        }
                    ],
                    "clusters": [],
                },
            ),
            (
                "dns_label_64",
                {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "d1",
                            "section": "10.16",
                            "title": [{"kind": "plainWord", "text": "Page"}],
                            "url": f"https://{'a' * 64}.example.org/p",
                        }
                    ],
                    "clusters": [],
                },
            ),
            (
                "dns_host_254",
                {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "d2",
                            "section": "10.16",
                            "title": [{"kind": "plainWord", "text": "Page"}],
                            "url": f"https://{'.'.join(['a' * 50] * 5)}.org/p",
                        }
                    ],
                    "clusters": [],
                },
            ),
        )
        for label, payload in cases:
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")

    def test_bare_at_with_zwnj_emits_invalid_handle(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [
                {
                    "id": "h1",
                    "section": "10.15",
                    "handle": "@\u200c",
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Post"}],
                }
            ],
            "clusters": [],
        }
        proc, _ = self._run_cli(payload)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        codes = {d.get("code") for d in plan.get("diagnostics", [])}
        self.assertIn("INVALID_HANDLE", codes)

    def test_duplicate_16kb_id_and_quote_unknown_id_clusters_bounded(self) -> None:
        big_id = "k" * 16000
        dup_payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [
                {
                    "id": big_id,
                    "section": "10.2",
                    "title": [{"kind": "plainWord", "text": "One"}],
                },
                {
                    "id": big_id,
                    "section": "10.2",
                    "title": [{"kind": "plainWord", "text": "Two"}],
                },
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "quote", "items": [{"recordId": big_id}]}
                for i in range(20)
            ],
        }
        unk_payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [],
            "clusters": [
                {"id": f"c{i}", "mode": "quote", "items": [{"recordId": big_id}]}
                for i in range(20)
            ],
        }
        for label, payload in (("duplicate_16kb_id", dup_payload), ("unknown_16kb_id", unk_payload)):
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")

    def test_bare_report_number_prefix_dropped(self) -> None:
        for rn in ("Report", "Working"):
            with self.subTest(reportNumber=rn):
                payload = {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [
                        {
                            "id": "rep1",
                            "section": "10.4",
                            "creators": [{"kind": "organisation", "name": "Marine Institute"}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Survey"}],
                            "reportNumber": rn,
                            "publisher": "Marine Institute",
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                self.assertEqual(plan.get("verdict"), "ready")
                bib = plan.get("bibliography", [])
                self.assertEqual(len(bib), 1, f"expected 1 bibliography entry for reportNumber={rn}")
                self.assertIn("Survey", bib[0].get("plain", ""))
                self.assertNotIn(f"({rn})", json.dumps(bib))


if __name__ == "__main__":
    unittest.main()
