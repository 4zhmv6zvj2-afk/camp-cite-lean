#!/usr/bin/env python3
"""Security, validation, refusal, and DoS estimator checks for IEEE CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestIEEESecurityBounds(unittest.TestCase):
    def _run_cli(
        self, payload: dict[str, object], timeout: float = 5.0
    ) -> tuple[subprocess.CompletedProcess[str], float]:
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

    def test_rejects_unknown_fields_and_cross_style_sections(self) -> None:
        cases = (
            (
                "doc_unknown_field",
                {"schemaVersion": 1, "style": "ieee", "records": [], "clusters": [], "bogus": 1},
                "bogus",
            ),
            (
                "record_unknown_field",
                {
                    "schemaVersion": 1,
                    "style": "ieee",
                    "records": [{"id": "r1", "section": "II.B", "inTextOnly": True}],
                    "clusters": [],
                },
                "inTextOnly",
            ),
            (
                "ctr_section_rejected",
                {
                    "schemaVersion": 1,
                    "style": "ieee",
                    "records": [{"id": "r1", "section": "G2.1"}],
                    "clusters": [],
                },
                "G2.1",
            ),
            (
                "apa_section_rejected",
                {
                    "schemaVersion": 1,
                    "style": "ieee",
                    "records": [{"id": "r1", "section": "10.1"}],
                    "clusters": [],
                },
                "10.1",
            ),
            (
                "harvard_au_section_rejected",
                {
                    "schemaVersion": 1,
                    "style": "ieee",
                    "records": [{"id": "r1", "section": "unsw_journal"}],
                    "clusters": [],
                },
                "unsw_journal",
            ),
        )
        for label, payload, needle in cases:
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                self.assertIn(needle, proc.stderr)

    def test_rejects_malformed_doi_and_url(self) -> None:
        bad_cases = (
            ("bad_doi_scheme", {"doi": "javascript:alert(1)"}),
            ("bad_doi_not_doi", {"doi": "https://example.org/not-a-doi"}),
            ("bad_url_scheme", {"url": "ftp://example.org/file"}),
            ("bad_url_space", {"url": "https://example.org/has space"}),
            ("bad_url_bidi", {"url": "https://example.org/\u202e"}),
        )
        for label, extra in bad_cases:
            with self.subTest(case=label):
                payload = {
                    "schemaVersion": 1,
                    "style": "ieee",
                    "records": [
                        {
                            "id": "r1",
                            "section": "II.M",
                            "creators": [{"kind": "person", "surname": "Patel", "initials": "A."}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Signals"}],
                            "containerTitle": "IEEE Trans. Signal Process.",
                            **extra,
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "INVALID_URL", f"{label}: unexpected error payload {err}")

    def test_oversized_narrative_surname_amplification_rejected_output_too_large(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "ieee",
            "records": [
                {
                    "id": "big_nar",
                    "section": "II.B",
                    "creators": [{"kind": "person", "surname": "S" * 16000, "initials": "A."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Signals"}],
                    "publisher": "Example Press",
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "narrative", "items": [{"recordId": "big_nar"}]}
                for i in range(60)
            ],
        }
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 2, f"expected rc=2 OUTPUT_TOO_LARGE, got {proc.returncode}")
        err = json.loads(proc.stderr)
        self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"Amplification guard took {elapsed:.3f}s (expected < 2.0s)")

    def test_large_unused_fields_with_high_cluster_count_fast(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "ieee",
            "records": [
                {
                    "id": "u1",
                    "section": "II.B",
                    "creators": [{"kind": "person", "surname": "Bramwell", "initials": "N."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Circuits"}],
                    "publisher": "Northbridge Press",
                    "arxivId": "x" * 8000,
                    "patentNumber": "y" * 8000,
                    "court": "z" * 8000,
                    "note": "n" * 8000,
                }
            ],
            "clusters": [
                {"id": f"cl{i:03d}", "mode": "narrative", "items": [{"recordId": "u1"}]}
                for i in range(400)
            ],
        }
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("renderedClusters", [])), 400)
        self.assertEqual(plan["renderedClusters"][0]["plain"], "Bramwell [1]")
        self.assertLess(elapsed, 2.0, f"High-cluster narrative took {elapsed:.3f}s (expected < 2.0s)")

    def test_explicitly_unsupported_long_sid_bounded_and_refusal_clears_outputs(self) -> None:
        refuse_payload = {
            "schemaVersion": 1,
            "style": "ieee",
            "records": [
                {
                    "id": "ok1",
                    "section": "II.B",
                    "creators": [{"kind": "person", "surname": "Smith", "initials": "A."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Circuits"}],
                    "publisher": "Example Press",
                },
                {
                    "id": "bad_ai",
                    "section": "unsupported_generative_ai",
                    "date": {"status": "published", "date": {"year": 2025}},
                    "title": [{"kind": "plainWord", "text": "Chat"}],
                },
            ],
            "clusters": [
                {"id": "c1", "mode": "parenthetical", "items": [{"recordId": "ok1"}, {"recordId": "bad_ai"}]}
            ],
        }
        proc, _ = self._run_cli(refuse_payload)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "refused")
        self.assertEqual(plan.get("renderedClusters"), [])
        self.assertEqual(plan.get("bibliography"), [])
        codes = {d.get("code") for d in plan.get("diagnostics", [])}
        self.assertIn("UNSUPPORTED_SECTION", codes)

        long_sid_payload = {
            "schemaVersion": 1,
            "style": "ieee",
            "records": [
                {
                    "id": f"u{i}",
                    "section": "unsupported_" + "a" * 16000,
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "T"}],
                }
                for i in range(35)
            ],
            "clusters": [],
        }
        proc2, elapsed2 = self._run_cli(long_sid_payload, timeout=4.0)
        self.assertEqual(proc2.returncode, 2, f"long sid: expected rc=2, got {proc2.returncode}")
        self.assertEqual(json.loads(proc2.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed2, 2.0, f"Long sid guard took {elapsed2:.3f}s")

    def test_secondary_of_emits_unsupported_secondary_and_is_budgeted(self) -> None:
        base_records = [
            {
                "id": "r1",
                "section": "II.B",
                "creators": [{"kind": "person", "surname": "Smith", "initials": "A."}],
                "date": {"status": "published", "date": {"year": 2020}},
                "title": [{"kind": "plainWord", "text": "First"}],
                "publisher": "Example Press",
            },
            {
                "id": "r2",
                "section": "II.B",
                "creators": [{"kind": "person", "surname": "Jones", "initials": "B."}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Second"}],
                "publisher": "Example Press",
            },
        ]
        proc, _ = self._run_cli(
            {
                "schemaVersion": 1,
                "style": "ieee",
                "records": base_records,
                "clusters": [
                    {
                        "id": "c_sec",
                        "mode": "parenthetical",
                        "items": [{"recordId": "r1", "secondaryOf": "r2"}],
                    }
                ],
            }
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "needs_input")
        codes = {d.get("code") for d in plan.get("diagnostics", [])}
        self.assertIn("UNSUPPORTED_SECONDARY_CITATION", codes)

        rid = "r" * 100
        amp_payload = {
            "schemaVersion": 1,
            "style": "ieee",
            "records": [{**base_records[0], "id": rid}, base_records[1]],
            "clusters": [
                {
                    "id": f"c{j}",
                    "mode": "parenthetical",
                    "items": [{"recordId": rid, "secondaryOf": "r2"}] * 1000,
                }
                for j in range(3)
            ],
        }
        proc2, elapsed2 = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc2.returncode, 2, f"secondaryOf amp: expected rc=2, got {proc2.returncode}")
        self.assertEqual(json.loads(proc2.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed2, 2.0, f"secondaryOf amp guard took {elapsed2:.3f}s")


if __name__ == "__main__":
    unittest.main()
