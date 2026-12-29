#!/usr/bin/env python3
"""Security, DoS, and estimator regression checks for Harvard AU (UNSW) CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestHarvardAuSecurityBounds(unittest.TestCase):
    def _run_cli(self, payload: dict, timeout: float = 5.0) -> tuple[subprocess.CompletedProcess[str], float]:
        if not CLI_BIN.exists():
            self.skipTest(f"CLI binary not built at {CLI_BIN}")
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

    def test_long_initials_31_records_fast(self) -> None:
        long_init = "BCDFG." * 2730
        self.assertEqual(len(long_init), 16380)
        records = [
            {
                "id": f"r{i:02d}",
                "section": "unsw_book",
                "creators": [{"kind": "person", "surname": f"Author{30 - i:02d}", "initials": long_init}],
                "date": {"status": "published", "date": {"year": 2020}},
                "title": [{"kind": "plainWord", "text": f"Book{i:02d}"}],
                "publisher": "Harbour Press",
                "publisherPlace": "Sydney",
            }
            for i in range(31)
        ]
        proc, elapsed = self._run_cli(
            {"schemaVersion": 1, "style": "harvard_au", "records": records, "clusters": []},
            timeout=4.0,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 31)
        self.assertLess(elapsed, 2.0, f"31 long-initials records took {elapsed:.3f}s (expected < 2.0s)")

    def test_1024_same_record_id_distinct_prefix_fast(self) -> None:
        items = [
            {
                "recordId": "bk1",
                "prefixText": ("x" * 280) + f" {i:04d}",
            }
            for i in range(1024)
        ]
        payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "bk1",
                    "section": "unsw_book",
                    "creators": [{"kind": "person", "surname": "Harbour", "initials": "G."}],
                    "date": {"status": "published", "date": {"year": 2021}},
                    "title": [{"kind": "plainWord", "text": "Coast"}],
                    "publisher": "Bayside Press",
                    "publisherPlace": "Melbourne",
                }
            ],
            "clusters": [{"id": "c_big", "mode": "parenthetical", "items": items}],
        }
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("renderedClusters", [])), 1)
        self.assertLess(elapsed, 2.0, f"1024 same-id items took {elapsed:.3f}s (expected < 2.0s)")

    def test_500_digit_edition_literal_fallback_fast(self) -> None:
        big_ed = "9" * 500
        payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "ed500",
                    "section": "unsw_book",
                    "creators": [{"kind": "person", "surname": "Harbour", "initials": "G."}],
                    "date": {"status": "published", "date": {"year": 2021}},
                    "title": [{"kind": "plainWord", "text": "Coast"}],
                    "edition": big_ed,
                    "publisher": "Bayside Press",
                    "publisherPlace": "Melbourne",
                }
            ],
            "clusters": [],
        }
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "ready")
        bib_plain = plan["bibliography"][0]["plain"]
        self.assertIn(big_ed, bib_plain)
        self.assertNotIn("edn", bib_plain)
        self.assertLess(elapsed, 2.0, f"500-digit edition took {elapsed:.3f}s (expected < 2.0s)")

    def test_harvard_au_large_fields_rejected_output_too_large(self) -> None:
        short_title_payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "st1",
                    "section": "unsw_book",
                    "date": {"status": "published", "date": {"year": 2021}},
                    "title": [{"kind": "plainWord", "text": "Coast"}],
                    "shortTitle": [{"kind": "plainWord", "text": "S" * 4000}],
                    "publisher": "Bayside Press",
                    "publisherPlace": "Melbourne",
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "st1"}]}
                for i in range(140)
            ],
        }
        season_payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": f"s{i:02d}",
                    "section": "unsw_book",
                    "creators": [{"kind": "person", "surname": "Harbour", "initials": "G."}],
                    "date": {"status": "published", "date": {"year": 2021, "season": "a-" * 8000}},
                    "title": [{"kind": "plainWord", "text": "Coast"}],
                    "publisher": "Bayside Press",
                    "publisherPlace": "Melbourne",
                }
                for i in range(25)
            ],
            "clusters": [],
        }
        for label, payload in (("shortTitle", short_title_payload), ("season", season_payload)):
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload, timeout=4.0)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")

    def test_harvard_au_long_legal_kmp_and_near_match_fast(self) -> None:
        long_cit = ("a" * 12000) + "b"
        near_court = ("a" * 4000) + "c"
        records = []
        for i in range(12):
            if i % 2 == 0:
                records.append(
                    {
                        "id": f"lc{i}",
                        "section": "aglc_case",
                        "title": [{"kind": "plainWord", "text": f"Case{i}"}],
                        "legalCitation": long_cit,
                        "court": near_court,
                        "date": {"status": "published", "date": {"year": 2024}},
                    }
                )
            else:
                records.append(
                    {
                        "id": f"lg{i}",
                        "section": "aglc_legislation",
                        "title": [{"kind": "plainWord", "text": f"Act{i}"}],
                        "legalCitation": long_cit,
                        "jurisdiction": near_court,
                        "date": {"status": "published", "date": {"year": 2024}},
                    }
                )
        proc, elapsed = self._run_cli(
            {"schemaVersion": 1, "style": "harvard_au", "records": records, "clusters": []},
            timeout=4.0,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 12)
        self.assertLess(elapsed, 2.0, f"Long HarvardAU legal KMP took {elapsed:.3f}s (expected < 2.0s)")

    def test_harvard_au_large_legislation_jurisdiction_rejected_fast(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "lg_big",
                    "section": "aglc_legislation",
                    "title": [{"kind": "plainWord", "text": "Coastal Act"}],
                    "jurisdiction": "J" * 16000,
                    "date": {"status": "published", "date": {"year": 2024}},
                }
            ],
            "clusters": [
                {
                    "id": f"c{i}",
                    "mode": "parenthetical",
                    "items": [{"recordId": "lg_big"} for _ in range(50)],
                }
                for i in range(50)
            ],
        }
        proc, elapsed = self._run_cli(payload, timeout=5.0)
        self.assertEqual(proc.returncode, 2, f"expected rc=2 OUTPUT_TOO_LARGE, got {proc.returncode}")
        err = json.loads(proc.stderr)
        self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"Large jurisdiction guard took {elapsed:.3f}s (expected < 2.0s)")

        small_payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": payload["records"],
            "clusters": [
                {"id": f"s{i}", "mode": "parenthetical", "items": [{"recordId": "lg_big"}]}
                for i in range(15)
            ],
        }
        proc2, elapsed2 = self._run_cli(small_payload, timeout=5.0)
        self.assertEqual(proc2.returncode, 0, proc2.stderr)
        self.assertEqual(json.loads(proc2.stdout).get("verdict"), "ready")
        self.assertLess(elapsed2, 2.0, f"Short-circuit jurisdiction took {elapsed2:.3f}s (expected < 2.0s)")

    def test_empty_clusters_and_multi_diagnostic_quote_rejected_fast(self) -> None:
        empty_clusters = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [{"id": "r1", "section": "unsw_book", "date": {"status": "published", "date": {"year": 2024}}, "title": [{"kind": "plainWord", "text": "T"}]}],
            "clusters": [{"id": f"c{i:04d}_" + "x" * 950, "mode": "parenthetical", "items": []} for i in range(1024)],
        }
        quote_diags = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [{"id": "r1", "section": "unsw_book", "date": {"status": "published", "date": {"year": 2024}}, "title": [{"kind": "plainWord", "text": "T"}]}],
            "clusters": [
                {
                    "id": f"q{j}",
                    "mode": "quote",
                    "items": [
                        {
                            "recordId": f"u{i}",
                            "secondaryOf": f"s{i}",
                            "locator": {"kind": "single", "page": 0},
                            "primaryLocator": {"kind": "single", "page": 0},
                        }
                        for i in range(750)
                    ],
                }
                for j in range(2)
            ],
        }
        for label, payload in (("empty_clusters", empty_clusters), ("quote_diags", quote_diags)):
            with self.subTest(case=label):
                proc, elapsed = self._run_cli(payload, timeout=4.0)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
                self.assertLess(elapsed, 2.0, f"{label} took {elapsed:.3f}s (expected < 2.0s)")

    def test_duplicate_version_word_collapsed_exact(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "sw_dup",
                    "section": "apa_software",
                    "creators": [{"kind": "organisation", "name": "Acme"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "properNoun", "text": "ToolC"}],
                    "version": "version version 2.0",
                }
            ],
            "clusters": [],
        }
        proc, _ = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        bib = json.loads(proc.stdout)["bibliography"][0]["plain"]
        self.assertEqual(bib, "Acme 2024, ToolC, version 2.0 [Computer software].")

    def test_isolated_diag_and_unsupported_sid_charges_rejected_fast(self) -> None:
        rid = "a" * 100
        base_rec = {
            "id": rid,
            "section": "unsw_book",
            "date": {"status": "published", "date": {"year": 2024}},
            "title": [{"kind": "plainWord", "text": "T"}],
        }
        cases = (
            ("invalid_loc", "parenthetical", {"recordId": rid, "locator": {"kind": "single", "page": 0}}),
            ("invalid_prim_loc", "parenthetical", {"recordId": rid, "primaryLocator": {"kind": "single", "page": 0}}),
            ("quote_diag", "quote", {"recordId": rid}),
        )
        for label, mode, item in cases:
            payload = {
                "schemaVersion": 1,
                "style": "harvard_au",
                "records": [base_rec],
                "clusters": [{"id": f"c{j}", "mode": mode, "items": [item] * 1000} for j in range(3)],
            }
            with self.subTest(case=label):
                proc, elapsed = self._run_cli(payload, timeout=4.0)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
                self.assertLess(elapsed, 2.0, f"{label} took {elapsed:.3f}s")

        unsup_payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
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
        proc, elapsed = self._run_cli(unsup_payload, timeout=4.0)
        self.assertEqual(proc.returncode, 2, f"unsup_sid: expected rc=2, got {proc.returncode}")
        self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"unsup_sid took {elapsed:.3f}s")

    def test_version_2048_repeats_tail_recursive_fast(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "harvard_au",
            "records": [
                {
                    "id": "sw_2048",
                    "section": "apa_software",
                    "creators": [{"kind": "organisation", "name": "Acme"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "properNoun", "text": "ToolV"}],
                    "version": "version " * 2048,
                }
            ],
            "clusters": [],
        }
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        bib = json.loads(proc.stdout)["bibliography"][0]["plain"]
        self.assertEqual(bib, "Acme 2024, ToolV, version [Computer software].")
        self.assertLess(elapsed, 2.0, f"version 2048 repeats took {elapsed:.3f}s")


if __name__ == "__main__":
    unittest.main()
