#!/usr/bin/env python3
"""Security, validation, refusal, and DoS estimator checks for Chicago 18th (NB + AD) CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestChicago18SecurityBounds(unittest.TestCase):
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
                "doc_unknown_field_nb",
                {"schemaVersion": 1, "style": "chicago_nb", "records": [], "clusters": [], "bogus": 1},
                "UNKNOWN_FIELD",
                "bogus",
            ),
            (
                "record_unknown_field_ad",
                {
                    "schemaVersion": 1,
                    "style": "chicago_ad",
                    "records": [{"id": "r1", "section": "ch14_book", "pubStatus": "early_access"}],
                    "clusters": [],
                },
                "UNKNOWN_FIELD",
                "pubStatus",
            ),
            (
                "ctr_section_rejected",
                {"schemaVersion": 1, "style": "chicago_nb", "records": [{"id": "r1", "section": "G2.1"}], "clusters": []},
                "INVALID_VALUE",
                "G2.1",
            ),
            (
                "apa_section_rejected",
                {"schemaVersion": 1, "style": "chicago_ad", "records": [{"id": "r1", "section": "10.1"}], "clusters": []},
                "INVALID_VALUE",
                "10.1",
            ),
            (
                "harvard_au_section_rejected",
                {"schemaVersion": 1, "style": "chicago_nb", "records": [{"id": "r1", "section": "unsw_journal"}], "clusters": []},
                "INVALID_VALUE",
                "unsw_journal",
            ),
            (
                "ieee_section_rejected",
                {"schemaVersion": 1, "style": "chicago_ad", "records": [{"id": "r1", "section": "II.M"}], "clusters": []},
                "INVALID_VALUE",
                "II.M",
            ),
            (
                "vancouver_section_rejected",
                {"schemaVersion": 1, "style": "chicago_nb", "records": [{"id": "r1", "section": "CM01"}], "clusters": []},
                "INVALID_VALUE",
                "CM01",
            ),
            (
                "mla9_section_rejected",
                {"schemaVersion": 1, "style": "chicago_ad", "records": [{"id": "r1", "section": "5.100_book"}], "clusters": []},
                "INVALID_VALUE",
                "5.100_book",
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
            ("bidi_publisher", {"publisher": "Press\u202e"}, "INVALID_CLEAN_TEXT"),
            (
                "bidi_given_name",
                {"creators": [{"kind": "person", "surname": "Smith", "givenName": "Jane\u202e"}]},
                "INVALID_CLEAN_TEXT",
            ),
        )
        for label, extra, err_code in bad_cases:
            with self.subTest(case=label):
                rec: dict[str, object] = {
                    "id": "r1",
                    "section": "ch14_book",
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Guide"}],
                }
                rec.update(extra)
                payload = {"schemaVersion": 1, "style": "chicago_nb", "records": [rec], "clusters": []}
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), err_code, f"{label}: unexpected {err}")

    def test_refused_unsupported_section_clears_clusters_notes_and_bibliography(self) -> None:
        for style in ("chicago_nb", "chicago_ad"):
            with self.subTest(style=style):
                payload = {
                    "schemaVersion": 1,
                    "style": style,
                    "records": [
                        {
                            "id": "u1",
                            "section": "unsupported_custom_source",
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Unsupported"}],
                        }
                    ],
                    "clusters": [{"id": "c1", "mode": "parenthetical", "items": [{"recordId": "u1"}]}],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                self.assertEqual(plan["verdict"], "refused")
                self.assertEqual(plan["renderedClusters"], [])
                self.assertEqual(plan["bibliography"], [])
                self.assertNotIn("notes", plan)
                self.assertEqual([d["code"] for d in plan["diagnostics"]], ["UNSUPPORTED_SECTION"])

    def test_chicago_ad_omits_notes_and_nb_emits_sequential_notes(self) -> None:
        base_records = [
            {
                "id": "b1",
                "section": "ch14_book",
                "creators": [{"kind": "person", "surname": "Alden", "givenName": "Clara"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Formal"}, {"kind": "plainWord", "text": "Notes"}],
                "publisher": "Example Press",
            }
        ]
        clusters = [
            {"id": "c1", "mode": "parenthetical", "items": [{"recordId": "b1", "locator": {"kind": "single", "page": 12}}]},
            {"id": "c2", "mode": "parenthetical", "items": [{"recordId": "b1", "locator": {"kind": "single", "page": 19}}]},
        ]
        proc_ad, _ = self._run_cli({"schemaVersion": 1, "style": "chicago_ad", "records": base_records, "clusters": clusters})
        self.assertEqual(proc_ad.returncode, 0, proc_ad.stderr)
        plan_ad = json.loads(proc_ad.stdout)
        self.assertEqual(plan_ad["verdict"], "ready")
        self.assertNotIn("notes", plan_ad)
        self.assertEqual(plan_ad["renderedClusters"][0]["plain"], "(Alden 2024, 12)")

        proc_nb, _ = self._run_cli({"schemaVersion": 1, "style": "chicago_nb", "records": base_records, "clusters": clusters})
        self.assertEqual(proc_nb.returncode, 0, proc_nb.stderr)
        plan_nb = json.loads(proc_nb.stdout)
        self.assertEqual(plan_nb["verdict"], "ready")
        self.assertEqual(len(plan_nb["notes"]), 2)
        self.assertEqual([n["number"] for n in plan_nb["notes"]], [1, 2])
        self.assertIn("Clara Alden", plan_nb["notes"][0]["plain"])
        self.assertNotIn("Ibid", plan_nb["notes"][1]["plain"])
        self.assertEqual(plan_nb["notes"][1]["plain"], "Alden, Formal Notes, 19.")

    def test_nb_multi_cluster_valid_not_falsely_rejected_while_amplification_blocked(self) -> None:
        # Valid multi-cluster paper: 30 books cited across 150 clusters (fullNoteBytes charged once per record).
        records = [
            {
                "id": f"b{i:02d}",
                "section": "ch14_book",
                "creators": [{"kind": "person", "surname": f"Author{i:02d}", "givenName": "Morgan"}],
                "date": {"status": "published", "date": {"year": 2020 + (i % 5)}},
                "title": [{"kind": "plainWord", "text": "Monograph"}, {"kind": "plainWord", "text": f"Volume{i:02d}"}],
                "publisher": "Example Academic Press",
            }
            for i in range(30)
        ]
        valid_clusters = [
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical",
                "items": [{"recordId": f"b{j % 30:02d}", "locator": {"kind": "single", "page": j + 1}}],
            }
            for j in range(150)
        ]
        proc_ok, elapsed_ok = self._run_cli({"schemaVersion": 1, "style": "chicago_nb", "records": records, "clusters": valid_clusters})
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        plan_ok = json.loads(proc_ok.stdout)
        self.assertEqual(plan_ok["verdict"], "ready")
        self.assertEqual(len(plan_ok["notes"]), 150)
        self.assertLess(elapsed_ok, 2.0)

        # Amplification attack: huge custom-role label + huge surname repeated across 200 NB clusters.
        amp_payload = {
            "schemaVersion": 1,
            "style": "chicago_nb",
            "records": [
                {
                    "id": "amp1",
                    "section": "ch14_book",
                    "creators": [
                        {
                            "kind": "person",
                            "surname": "S" * 4000,
                            "givenName": "Ada",
                            "role": {"custom": "R" * 4000},
                        }
                    ],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Title"}],
                    "publisher": "Example Press",
                }
            ],
            "clusters": [
                {"id": f"a{j:03d}", "mode": "parenthetical", "items": [{"recordId": "amp1"}]}
                for j in range(200)
            ],
        }
        self.assertLess(len(json.dumps(amp_payload).encode("utf-8")), 1048576)
        proc_amp, elapsed_amp = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc_amp.returncode, 2, f"expected rc=2, got {proc_amp.returncode}")
        self.assertEqual(json.loads(proc_amp.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed_amp, 2.0)

    def test_ad_inline_personal_comm_amplification_and_collection_cap(self) -> None:
        # AD personal-comm inline note amplification.
        amp_ad = {
            "schemaVersion": 1,
            "style": "chicago_ad",
            "records": [
                {
                    "id": "pc1",
                    "section": "ch14_personal_comm",
                    "creators": [{"kind": "person", "surname": "Lee", "givenName": "Mary"}],
                    "genre": "email message to author",
                    "note": "N" * 8000,
                    "date": {"status": "published", "date": {"year": 2024, "month": 5, "day": 14}},
                }
            ],
            "clusters": [
                {"id": f"p{j:03d}", "mode": "parenthetical", "items": [{"recordId": "pc1"}]}
                for j in range(200)
            ],
        }
        proc_ad, elapsed = self._run_cli(amp_ad, timeout=4.0)
        self.assertEqual(proc_ad.returncode, 2, f"expected rc=2, got {proc_ad.returncode}")
        self.assertEqual(json.loads(proc_ad.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0)

        # > 4096 total cluster items across clusters rejected with COLLECTION_TOO_LARGE.
        over_cap = {
            "schemaVersion": 1,
            "style": "chicago_nb",
            "records": [
                {
                    "id": "b1",
                    "section": "ch14_book",
                    "creators": [{"kind": "person", "surname": "Smith", "givenName": "Jane"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Guide"}],
                    "publisher": "Example Press",
                }
            ],
            "clusters": [
                {"id": f"c{k}", "mode": "parenthetical", "items": [{"recordId": "b1"}] * 900}
                for k in range(5)
            ],
        }
        proc_cap, _ = self._run_cli(over_cap)
        self.assertEqual(proc_cap.returncode, 2)
        self.assertEqual(json.loads(proc_cap.stderr).get("error"), "COLLECTION_TOO_LARGE")

    def test_nb_secondary_of_full_note_amplification_blocked(self) -> None:
        payload = {
            "schemaVersion": 1, "style": "chicago_nb",
            "records": [
                {
                    "id": "orig", "section": "ch14_book",
                    "creators": [{"kind": "person", "surname": "Alden", "givenName": "Clara"}],
                    "date": {"status": "published", "date": {"year": 2020}},
                    "title": [{"kind": "plainWord", "text": "Origin"}],
                    "publisher": "P" * 5000,
                },
                {
                    "id": "sec", "section": "ch14_book",
                    "creators": [{"kind": "person", "surname": "Boyd", "givenName": "Evan"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Survey"}],
                    "publisher": "North Press",
                },
            ],
            "clusters": [
                {"id": f"s{j:03d}", "mode": "parenthetical", "items": [{"recordId": "sec", "secondaryOf": "orig"}]}
                for j in range(150)
            ],
        }
        self.assertLess(len(json.dumps(payload).encode("utf-8")), 1048576)
        proc, elapsed = self._run_cli(payload, timeout=4.0)
        self.assertEqual(proc.returncode, 2, f"expected rc=2, got {proc.returncode}")
        self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0)

    def test_short_note_translator_container_and_locator_amplification_blocked(self) -> None:
        cases = (
            ("translators_nb", "chicago_nb", {
                "id": "t1", "section": "ch14_translated_book",
                "translators": [{"kind": "person", "surname": "T" * 5000, "givenName": "Eve"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Work"}],
            }),
            ("container_title_ad", "chicago_ad", {
                "id": "c1", "section": "ch14_journal",
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [], "containerTitle": "C" * 5000,
            }),
            ("record_locator_nb", "chicago_nb", {
                "id": "l1", "section": "ch14_book",
                "creators": [{"kind": "person", "surname": "Lee", "givenName": "Sam"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Book"}],
                "locator": {"kind": "custom", "text": "L" * 5000},
            }),
        )
        for label, style, rec in cases:
            with self.subTest(case=label):
                payload = {
                    "schemaVersion": 1, "style": style, "records": [rec],
                    "clusters": [
                        {"id": f"k{j:03d}", "mode": "parenthetical", "items": [{"recordId": rec["id"]}]}
                        for j in range(150)
                    ],
                }
                self.assertLess(len(json.dumps(payload).encode("utf-8")), 1048576)
                proc, elapsed = self._run_cli(payload, timeout=4.0)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
                self.assertLess(elapsed, 2.0)


if __name__ == "__main__":
    unittest.main()
