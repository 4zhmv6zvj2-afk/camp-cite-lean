#!/usr/bin/env python3
"""CLI tests for multi-style wire foundation (givenName, notes omission, byte budget)."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestWireFoundation(unittest.TestCase):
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

    def test_given_name_accepted_with_omitted_or_null_initials_across_styles(self) -> None:
        style_cases = (
            ("harvard_ctr", "G1.1", {"publisher": "Example Press"}),
            ("apa7", "10.2", {"publisher": "Example Press"}),
            ("harvard_au", "unsw_book", {"publisher": "Example Press", "publisherPlace": "Sydney"}),
            ("ieee", "II.B", {"publisher": "Example Press"}),
            ("vancouver", "CM02", {"publisher": "Example Press"}),
            ("mla9", "5.100_book", {"publisher": "Example Press"}),
            ("chicago_ad", "ch14_book", {"publisher": "Example Press"}),
            ("chicago_nb", "ch14_book", {"publisher": "Example Press"}),
        )
        for style, section, extra in style_cases:
            for label, creator in (
                ("omitted_initials", {"kind": "person", "surname": "Lovelace", "givenName": "Ada"}),
                ("null_initials", {"kind": "person", "surname": "Lovelace", "initials": None, "givenName": "Ada"}),
                (
                    "both_fields",
                    {"kind": "person", "surname": "Lovelace", "initials": "A.", "givenName": "Ada"},
                ),
            ):
                with self.subTest(style=style, case=label):
                    payload = {
                        "schemaVersion": 1,
                        "style": style,
                        "records": [
                            {
                                "id": "r1",
                                "section": section,
                                "creators": [creator],
                                "date": {"status": "published", "date": {"year": 2024}},
                                "title": [{"kind": "plainWord", "text": "Analytical"}],
                                **extra,
                            }
                        ],
                        "clusters": [{"id": "c1", "mode": "parenthetical", "items": [{"recordId": "r1"}]}],
                    }
                    proc, _ = self._run_cli(payload)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    plan = json.loads(proc.stdout)
                    self.assertEqual(plan.get("verdict"), "ready")
                    self.assertEqual(len(plan.get("renderedClusters", [])), 1)
                    self.assertIn("Lovelace", plan["bibliography"][0]["plain"])
                    if style == "chicago_nb":
                        self.assertEqual(len(plan.get("notes", [])), 1)
                        self.assertIn("Ada Lovelace", plan["notes"][0]["plain"])
                    else:
                        self.assertNotIn("notes", plan)

    def test_missing_initials_without_given_name_rejected_with_missing_field(self) -> None:
        bad_creators = (
            ("omitted_both", {"kind": "person", "surname": "Lovelace"}),
            ("null_initials_no_given_name", {"kind": "person", "surname": "Lovelace", "initials": None}),
            (
                "null_initials_null_given_name",
                {"kind": "person", "surname": "Lovelace", "initials": None, "givenName": None},
            ),
            ("omitted_initials_null_given_name", {"kind": "person", "surname": "Lovelace", "givenName": None}),
        )
        for label, creator in bad_creators:
            with self.subTest(case=label):
                payload = {
                    "schemaVersion": 1,
                    "style": "harvard_ctr",
                    "records": [
                        {
                            "id": "r1",
                            "section": "G1.1",
                            "creators": [creator],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Analytical"}],
                            "publisher": "Example Press",
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "MISSING_FIELD")
                self.assertIn("initials", err.get("message", ""))

    def test_given_name_clean_text_and_type_validation_preserved(self) -> None:
        bad_cases = (
            ("given_name_bidi", {"kind": "person", "surname": "Lovelace", "givenName": "Ada\u202e"}, "INVALID_CLEAN_TEXT"),
            ("given_name_wrong_type", {"kind": "person", "surname": "Lovelace", "givenName": 42}, "INVALID_VALUE"),
            ("initials_wrong_type_with_given_name", {"kind": "person", "surname": "Lovelace", "initials": 42, "givenName": "Ada"}, "INVALID_VALUE"),
            ("initials_bidi_with_given_name", {"kind": "person", "surname": "Lovelace", "initials": "A\u202e", "givenName": "Ada"}, "INVALID_CLEAN_TEXT"),
        )
        for label, creator, expected_code in bad_cases:
            with self.subTest(case=label):
                payload = {
                    "schemaVersion": 1,
                    "style": "harvard_ctr",
                    "records": [
                        {
                            "id": "r1",
                            "section": "G1.1",
                            "creators": [creator],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Analytical"}],
                            "publisher": "Example Press",
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), expected_code)

    def test_non_footnote_plans_omit_notes_key_across_styles(self) -> None:
        cases = (
            ("harvard_ctr", "G1.1", {"publisher": "Example Press"}),
            ("apa7", "10.2", {"publisher": "Example Press"}),
            ("harvard_au", "unsw_book", {"publisher": "Example Press", "publisherPlace": "Sydney"}),
            ("ieee", "II.B", {"publisher": "Example Press"}),
            ("vancouver", "CM02", {"publisher": "Example Press"}),
            ("mla9", "5.100_book", {"publisher": "Example Press"}),
            ("chicago_ad", "ch14_book", {"publisher": "Example Press"}),
        )
        for style, section, extra in cases:
            with self.subTest(style=style):
                payload = {
                    "schemaVersion": 1,
                    "style": style,
                    "records": [
                        {
                            "id": "r1",
                            "section": section,
                            "creators": [{"kind": "person", "surname": "Smith", "initials": "A."}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Guide"}],
                            **extra,
                        }
                    ],
                    "clusters": [{"id": "c1", "mode": "parenthetical", "items": [{"recordId": "r1"}]}],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                plan = json.loads(proc.stdout)
                self.assertEqual(
                    list(plan.keys()),
                    ["verdict", "renderedClusters", "bibliography", "diagnostics"],
                )
                self.assertNotIn("notes", plan)

    def test_large_given_name_amplification_triggers_output_too_large(self) -> None:
        clusters = [
            {"id": f"c{i:03d}", "mode": "parenthetical", "items": [{"recordId": "r1"}]}
            for i in range(100)
        ]
        control_payload = {
            "schemaVersion": 1,
            "style": "harvard_ctr",
            "records": [
                {
                    "id": "r1",
                    "section": "G1.1",
                    "creators": [{"kind": "person", "surname": "S", "initials": "A."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "T"}],
                    "publisher": "P",
                }
            ],
            "clusters": clusters,
        }
        proc_ok, _ = self._run_cli(control_payload)
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        plan_ok = json.loads(proc_ok.stdout)
        self.assertEqual(plan_ok.get("verdict"), "ready")
        self.assertEqual(len(plan_ok.get("renderedClusters", [])), 100)

        amp_payload = {
            "schemaVersion": 1,
            "style": "harvard_ctr",
            "records": [
                {
                    "id": "r1",
                    "section": "G1.1",
                    "creators": [{"kind": "person", "surname": "S", "givenName": "a" * 8000}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "T"}],
                    "publisher": "P",
                }
            ],
            "clusters": clusters,
        }
        self.assertLess(len(json.dumps(amp_payload).encode("utf-8")), 1048576)
        proc_amp, elapsed = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc_amp.returncode, 2, f"expected rc=2, got {proc_amp.returncode}")
        err = json.loads(proc_amp.stderr)
        self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"givenName amplification guard took {elapsed:.3f}s")


if __name__ == "__main__":
    unittest.main()
