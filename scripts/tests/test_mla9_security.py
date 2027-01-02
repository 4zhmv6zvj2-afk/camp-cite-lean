#!/usr/bin/env python3
"""Security, validation, refusal, and DoS estimator checks for MLA 9th CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestMLA9SecurityBounds(unittest.TestCase):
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
                {"schemaVersion": 1, "style": "mla9", "records": [], "clusters": [], "bogus": 1},
                "UNKNOWN_FIELD",
                "bogus",
            ),
            (
                "record_unknown_field",
                {
                    "schemaVersion": 1,
                    "style": "mla9",
                    "records": [{"id": "r1", "section": "5.100_book", "edition": "2nd ed."}],
                    "clusters": [],
                },
                "UNKNOWN_FIELD",
                "edition",
            ),
            (
                "second_container_unknown_field",
                {
                    "schemaVersion": 1,
                    "style": "mla9",
                    "records": [
                        {
                            "id": "r1",
                            "section": "5.100_journal",
                            "secondContainer": {"title": "Archive", "bogus": 1},
                        }
                    ],
                    "clusters": [],
                },
                "UNKNOWN_FIELD",
                "bogus",
            ),
            (
                "ctr_section_rejected",
                {"schemaVersion": 1, "style": "mla9", "records": [{"id": "r1", "section": "G2.1"}], "clusters": []},
                "INVALID_VALUE",
                "G2.1",
            ),
            (
                "apa_section_rejected",
                {"schemaVersion": 1, "style": "mla9", "records": [{"id": "r1", "section": "10.1"}], "clusters": []},
                "INVALID_VALUE",
                "10.1",
            ),
            (
                "harvard_au_section_rejected",
                {"schemaVersion": 1, "style": "mla9", "records": [{"id": "r1", "section": "unsw_journal"}], "clusters": []},
                "INVALID_VALUE",
                "unsw_journal",
            ),
            (
                "ieee_section_rejected",
                {"schemaVersion": 1, "style": "mla9", "records": [{"id": "r1", "section": "II.M"}], "clusters": []},
                "INVALID_VALUE",
                "II.M",
            ),
            (
                "vancouver_section_rejected",
                {"schemaVersion": 1, "style": "mla9", "records": [{"id": "r1", "section": "CM01"}], "clusters": []},
                "INVALID_VALUE",
                "CM01",
            ),
        )
        for label, payload, err_code, needle in cases:
            with self.subTest(case=label):
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), err_code, f"{label}: unexpected {err}")
                self.assertIn(needle, err.get("message", ""))

    def test_rejects_malformed_doi_url_and_clean_text(self) -> None:
        bad_cases = (
            ("bad_doi_scheme", {"doi": "javascript:alert(1)"}, "INVALID_URL"),
            ("bad_doi_not_doi", {"doi": "https://example.org/not-a-doi"}, "INVALID_URL"),
            ("bad_url_scheme", {"url": "ftp://example.org/file"}, "INVALID_URL"),
            ("bad_url_space", {"url": "https://example.org/has space"}, "INVALID_URL"),
            ("bad_url_bidi", {"url": "https://example.org/\u202e"}, "INVALID_URL"),
            ("bad_url_trailing_dot", {"url": "https://example.org/paper."}, "INVALID_URL"),
            ("bad_c2_url", {"secondContainer": {"title": "Archive", "url": "ftp://example.org/c2"}}, "INVALID_URL"),
            ("bidi_publisher", {"publisher": "Press\u202e"}, "INVALID_CLEAN_TEXT"),
            (
                "bidi_given_name",
                {"creators": [{"kind": "person", "surname": "Patel", "givenName": "Asha\u202e"}]},
                "INVALID_CLEAN_TEXT",
            ),
            (
                "missing_initials_and_given_name",
                {"creators": [{"kind": "person", "surname": "Patel"}]},
                "MISSING_FIELD",
            ),
        )
        for label, extra, expected_code in bad_cases:
            with self.subTest(case=label):
                base_rec: dict[str, object] = {
                    "id": "r1",
                    "section": "5.100_journal",
                    "creators": [{"kind": "person", "surname": "Patel", "givenName": "Asha"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Coastal"}, {"kind": "plainWord", "text": "Notes"}],
                    "containerTitle": "Journal of Coastal Studies",
                }
                base_rec.update(extra)
                payload = {"schemaVersion": 1, "style": "mla9", "records": [base_rec], "clusters": []}
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), expected_code, f"{label}: unexpected {err}")

    def test_second_container_amplification_rejected_output_too_large(self) -> None:
        control = {
            "schemaVersion": 1,
            "style": "mla9",
            "records": [
                {
                    "id": "c2_small",
                    "section": "5.100_journal",
                    "creators": [{"kind": "person", "surname": "Bramwell", "givenName": "Nora"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Estuarine"}, {"kind": "plainWord", "text": "Gradients"}],
                    "containerTitle": "Journal of Tidal Systems",
                    "volume": "19",
                    "issue": "2",
                    "locator": {"kind": "numericRange", "start": 101, "finish": 118},
                    "secondContainer": {
                        "title": "Coastal Archive",
                        "url": "https://example.org/archive/101",
                    },
                }
            ],
            "clusters": [{"id": "c0", "mode": "parenthetical", "items": [{"recordId": "c2_small"}]}],
        }
        proc_ok, _ = self._run_cli(control)
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        plan_ok = json.loads(proc_ok.stdout)
        self.assertEqual(plan_ok.get("verdict"), "ready")
        self.assertIn("Coastal Archive, example.org/archive/101.", plan_ok["bibliography"][0]["plain"])

        amp_payload = {
            "schemaVersion": 1,
            "style": "mla9",
            "records": [
                {
                    "id": "c2_big",
                    "section": "5.100_journal",
                    "creators": [{"kind": "person", "surname": "Bramwell", "givenName": "Nora"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Estuarine"}],
                    "containerTitle": "Journal of Tidal Systems",
                    "secondContainer": {"title": "A" * 12000},
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "c2_big"}]}
                for i in range(60)
            ],
        }
        self.assertLess(len(json.dumps(amp_payload).encode("utf-8")), 1048576)
        proc_amp, elapsed = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc_amp.returncode, 2, f"expected rc=2 OUTPUT_TOO_LARGE, got {proc_amp.returncode}")
        self.assertEqual(json.loads(proc_amp.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"secondContainer amplification guard took {elapsed:.3f}s")

    def test_given_name_and_custom_role_amplification_rejected_output_too_large(self) -> None:
        given_payload = {
            "schemaVersion": 1,
            "style": "mla9",
            "records": [
                {
                    "id": "big_given",
                    "section": "5.100_book",
                    "creators": [{"kind": "person", "surname": "Smith", "givenName": "A" * 16000}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Notes"}],
                    "publisher": "Example Press",
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "big_given"}]}
                for i in range(60)
            ],
        }
        proc_g, elapsed_g = self._run_cli(given_payload, timeout=4.0)
        self.assertEqual(proc_g.returncode, 2, f"givenName: expected rc=2 OUTPUT_TOO_LARGE, got {proc_g.returncode}")
        self.assertEqual(json.loads(proc_g.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed_g, 2.0, f"givenName amplification guard took {elapsed_g:.3f}s")

        for field in ("creators", "editors"):
            with self.subTest(field=field):
                role_payload = {
                    "schemaVersion": 1,
                    "style": "mla9",
                    "records": [
                        {
                            "id": "big_role",
                            "section": "5.100_book",
                            field: [
                                {
                                    "kind": "person",
                                    "surname": "Smith",
                                    "givenName": "Alice",
                                    "role": {"custom": " " + "R" * 15990},
                                }
                            ],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Notes"}],
                            "publisher": "Example Press",
                        }
                    ],
                    "clusters": [
                        {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "big_role"}]}
                        for i in range(60)
                    ],
                }
                proc_r, elapsed_r = self._run_cli(role_payload, timeout=4.0)
                self.assertEqual(proc_r.returncode, 2, f"{field}: expected rc=2 OUTPUT_TOO_LARGE, got {proc_r.returncode}")
                self.assertEqual(json.loads(proc_r.stderr).get("error"), "OUTPUT_TOO_LARGE")
                self.assertLess(elapsed_r, 2.0, f"Custom role amplification guard ({field}) took {elapsed_r:.3f}s")

    def test_refused_sections_and_long_unsupported_sid_budget(self) -> None:
        for sec in ("5.131", "5.132"):
            with self.subTest(section=sec):
                refuse_payload = {
                    "schemaVersion": 1,
                    "style": "mla9",
                    "records": [
                        {
                            "id": "ok1",
                            "section": "5.100_book",
                            "creators": [{"kind": "person", "surname": "Smith", "givenName": "Alice"}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Notes"}],
                            "publisher": "Example Press",
                        },
                        {
                            "id": "unsup1",
                            "section": sec,
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Cross"}, {"kind": "plainWord", "text": "Ref"}],
                        },
                    ],
                    "clusters": [
                        {"id": "c1", "mode": "parenthetical", "items": [{"recordId": "ok1"}, {"recordId": "unsup1"}]}
                    ],
                }
                proc, _ = self._run_cli(refuse_payload)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                self.assertEqual(plan.get("verdict"), "refused")
                self.assertEqual(plan.get("renderedClusters"), [])
                self.assertEqual(plan.get("bibliography"), [])
                self.assertIn("UNSUPPORTED_SECTION", {d.get("code") for d in plan.get("diagnostics", [])})

        long_sid_payload = {
            "schemaVersion": 1,
            "style": "mla9",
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


if __name__ == "__main__":
    unittest.main()
