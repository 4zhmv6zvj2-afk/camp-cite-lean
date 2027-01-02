#!/usr/bin/env python3
"""Security, validation, refusal, and DoS estimator checks for Vancouver CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestVancouverSecurityBounds(unittest.TestCase):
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
                {"schemaVersion": 1, "style": "vancouver", "records": [], "clusters": [], "bogus": 1},
                "bogus",
            ),
            (
                "record_unknown_field",
                {
                    "schemaVersion": 1,
                    "style": "vancouver",
                    "records": [{"id": "r1", "section": "CM01", "inTextOnly": True}],
                    "clusters": [],
                },
                "inTextOnly",
            ),
            (
                "ctr_section_rejected",
                {"schemaVersion": 1, "style": "vancouver", "records": [{"id": "r1", "section": "G2.1"}], "clusters": []},
                "G2.1",
            ),
            (
                "apa_section_rejected",
                {"schemaVersion": 1, "style": "vancouver", "records": [{"id": "r1", "section": "10.1"}], "clusters": []},
                "10.1",
            ),
            (
                "harvard_au_section_rejected",
                {"schemaVersion": 1, "style": "vancouver", "records": [{"id": "r1", "section": "unsw_journal"}], "clusters": []},
                "unsw_journal",
            ),
            (
                "ieee_section_rejected",
                {"schemaVersion": 1, "style": "vancouver", "records": [{"id": "r1", "section": "II.M"}], "clusters": []},
                "II.M",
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
            ("bad_url_trailing_dot", {"url": "https://example.org/paper."}),
        )
        for label, extra in bad_cases:
            with self.subTest(case=label):
                payload = {
                    "schemaVersion": 1,
                    "style": "vancouver",
                    "records": [
                        {
                            "id": "r1",
                            "section": "CM01",
                            "creators": [{"kind": "person", "surname": "Patel", "initials": "AR"}],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Clinical"}, {"kind": "plainWord", "text": "outcomes"}],
                            "containerTitle": "J Med Syst",
                            **extra,
                        }
                    ],
                    "clusters": [],
                }
                proc, _ = self._run_cli(payload)
                self.assertEqual(proc.returncode, 2, f"{label}: expected rc=2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "INVALID_URL", f"{label}: unexpected {err}")

    def test_personal_comm_cluster_amplification_rejected_output_too_large(self) -> None:
        control = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [
                {
                    "id": "pc_small",
                    "section": "CM13",
                    "creators": [{"kind": "person", "surname": "Bramwell", "initials": "NR"}],
                    "date": {"status": "published", "date": {"year": 2024, "month": 6, "day": 12}},
                    "note": "email",
                }
            ],
            "clusters": [{"id": "c0", "mode": "parenthetical", "items": [{"recordId": "pc_small"}]}],
        }
        proc_ok, _ = self._run_cli(control)
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        plan_ok = json.loads(proc_ok.stdout)
        self.assertEqual(plan_ok.get("verdict"), "ready")
        self.assertEqual(plan_ok.get("bibliography"), [])
        self.assertEqual(
            plan_ok["renderedClusters"][0]["plain"],
            "(Bramwell NR, personal communication, 2024 Jun 12, email)",
        )

        amp_payload = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [
                {
                    "id": "pc_big",
                    "section": "CM13",
                    "creators": [{"kind": "person", "surname": "Bramwell", "initials": "NR"}],
                    "date": {"status": "published", "date": {"year": 2024, "month": 6, "day": 12}},
                    "note": "x" * 12000,
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "pc_big"}]}
                for i in range(60)
            ],
        }
        self.assertLess(len(json.dumps(amp_payload).encode("utf-8")), 1048576)
        proc_amp, elapsed = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc_amp.returncode, 2, f"expected rc=2 OUTPUT_TOO_LARGE, got {proc_amp.returncode}")
        self.assertEqual(json.loads(proc_amp.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"Personal comm amplification guard took {elapsed:.3f}s")

    def test_narrative_surname_amplification_rejected_output_too_large(self) -> None:
        payload = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [
                {
                    "id": "big_nar",
                    "section": "CM02",
                    "creators": [{"kind": "person", "surname": "S" * 16000, "initials": "A"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Medicine"}],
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
        self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed, 2.0, f"Narrative amplification guard took {elapsed:.3f}s")

    def test_narrative_custom_role_amplification_rejected_output_too_large(self) -> None:
        for field in ("creators", "editors"):
            with self.subTest(field=field):
                payload = {
                    "schemaVersion": 1,
                    "style": "vancouver",
                    "records": [
                        {
                            "id": "big_role",
                            "section": "CM02",
                            field: [
                                {
                                    "kind": "person",
                                    "surname": "Smith",
                                    "initials": "A",
                                    "role": {"custom": " " + "R" * 15990},
                                }
                            ],
                            "date": {"status": "published", "date": {"year": 2024}},
                            "title": [{"kind": "plainWord", "text": "Medicine"}],
                            "publisher": "Example Press",
                        }
                    ],
                    "clusters": [
                        {"id": f"c{i}", "mode": "narrative", "items": [{"recordId": "big_role"}]}
                        for i in range(60)
                    ],
                }
                proc, elapsed = self._run_cli(payload, timeout=4.0)
                self.assertEqual(proc.returncode, 2, f"{field}: expected rc=2 OUTPUT_TOO_LARGE, got {proc.returncode}")
                self.assertEqual(json.loads(proc.stderr).get("error"), "OUTPUT_TOO_LARGE")
                self.assertLess(elapsed, 2.0, f"Custom role amplification guard ({field}) took {elapsed:.3f}s")

    def test_archaic_cm06_and_long_unsupported_sid_refusal_and_budget(self) -> None:
        refuse_payload = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [
                {
                    "id": "ok1",
                    "section": "CM02",
                    "creators": [{"kind": "person", "surname": "Smith", "initials": "AB"}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Clinical"}, {"kind": "plainWord", "text": "notes"}],
                    "publisher": "Example Press",
                },
                {
                    "id": "archaic1",
                    "section": "CM06",
                    "date": {"status": "published", "date": {"year": 1995}},
                    "title": [{"kind": "plainWord", "text": "Legacy"}, {"kind": "plainWord", "text": "bibliography"}],
                },
            ],
            "clusters": [
                {"id": "c1", "mode": "parenthetical", "items": [{"recordId": "ok1"}, {"recordId": "archaic1"}]}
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
            "style": "vancouver",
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

    def test_secondary_of_emits_error_and_is_budgeted(self) -> None:
        base_records = [
            {
                "id": "r1",
                "section": "CM02",
                "creators": [{"kind": "person", "surname": "Smith", "initials": "AB"}],
                "date": {"status": "published", "date": {"year": 2020}},
                "title": [{"kind": "plainWord", "text": "First"}],
                "publisher": "Example Press",
            },
            {
                "id": "r2",
                "section": "CM02",
                "creators": [{"kind": "person", "surname": "Jones", "initials": "CD"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Second"}],
                "publisher": "Example Press",
            },
        ]
        proc, _ = self._run_cli(
            {
                "schemaVersion": 1,
                "style": "vancouver",
                "records": base_records,
                "clusters": [
                    {"id": "c_sec", "mode": "parenthetical", "items": [{"recordId": "r1", "secondaryOf": "r2"}]}
                ],
            }
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        plan = json.loads(proc.stdout)
        self.assertEqual(plan.get("verdict"), "needs_input")
        self.assertIn("UNSUPPORTED_SECONDARY_CITATION", {d.get("code") for d in plan.get("diagnostics", [])})

        rid = "r" * 100
        amp_payload = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [{**base_records[0], "id": rid}, base_records[1]],
            "clusters": [
                {"id": f"c{j}", "mode": "parenthetical", "items": [{"recordId": rid, "secondaryOf": "r2"}] * 1000}
                for j in range(3)
            ],
        }
        proc2, elapsed2 = self._run_cli(amp_payload, timeout=4.0)
        self.assertEqual(proc2.returncode, 2, f"secondaryOf amp: expected rc=2, got {proc2.returncode}")
        self.assertEqual(json.loads(proc2.stderr).get("error"), "OUTPUT_TOO_LARGE")
        self.assertLess(elapsed2, 2.0, f"secondaryOf amp guard took {elapsed2:.3f}s")


if __name__ == "__main__":
    unittest.main()
