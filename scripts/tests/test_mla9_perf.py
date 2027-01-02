#!/usr/bin/env python3
"""Performance & O(N log N) disambiguation/sorting regression checks for MLA 9th CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestMLA9PerfBounds(unittest.TestCase):
    def _run_timed(self, payload: dict[str, object]) -> tuple[dict[str, object], float, float]:
        self.assertTrue(CLI_BIN.is_file(), f"CLI binary missing at {CLI_BIN}; run 'lake build' first")
        raw = json.dumps(payload, ensure_ascii=False)
        t_wall0 = time.monotonic()
        t_cpu0 = time.process_time()
        proc = subprocess.run(
            [str(CLI_BIN)],
            input=raw,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=5.0,
            check=False,
        )
        cpu_elapsed = time.process_time() - t_cpu0
        wall_elapsed = time.monotonic() - t_wall0
        self.assertEqual(proc.returncode, 0, f"CLI failed: {proc.stderr}")
        return json.loads(proc.stdout), cpu_elapsed, wall_elapsed

    def test_300_records_500_clusters_with_disambig_and_three_em_dash_fast(self) -> None:
        special_records: list[dict[str, object]] = [
            {
                "id": "alv1",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Alvarez", "givenName": "Elena"}],
                "date": {"status": "published", "date": {"year": 2021}},
                "title": [{"kind": "plainWord", "text": "Coastal"}, {"kind": "plainWord", "text": "Marshes"}],
                "shortTitle": [{"kind": "plainWord", "text": "Coastal"}],
                "publisher": "Example Press",
            },
            {
                "id": "alv2",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Alvarez", "givenName": "Elena"}],
                "date": {"status": "published", "date": {"year": 2023}},
                "title": [{"kind": "plainWord", "text": "Tidal"}, {"kind": "plainWord", "text": "Estuaries"}],
                "shortTitle": [{"kind": "plainWord", "text": "Tidal"}],
                "publisher": "Example Press",
            },
            {
                "id": "sm_a",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Smith", "givenName": "Alice"}],
                "date": {"status": "published", "date": {"year": 2022}},
                "title": [{"kind": "plainWord", "text": "Alpine"}, {"kind": "plainWord", "text": "Trails"}],
                "publisher": "Example Press",
            },
            {
                "id": "sm_b",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Smith", "givenName": "Bernard"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Basin"}, {"kind": "plainWord", "text": "Hydrology"}],
                "publisher": "Example Press",
            },
            {
                "id": "ct_ja",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Carter", "givenName": "Jane"}],
                "date": {"status": "published", "date": {"year": 2020}},
                "title": [{"kind": "plainWord", "text": "Cedar"}, {"kind": "plainWord", "text": "Forests"}],
                "publisher": "Example Press",
            },
            {
                "id": "ct_jo",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": "Carter", "givenName": "John"}],
                "date": {"status": "published", "date": {"year": 2025}},
                "title": [{"kind": "plainWord", "text": "Delta"}, {"kind": "plainWord", "text": "Sediments"}],
                "publisher": "Example Press",
            },
        ]
        bulk_records: list[dict[str, object]] = [
            {
                "id": f"r{i:03d}",
                "section": "5.100_journal",
                "creators": [
                    {"kind": "person", "surname": f"Writer{i:03d}", "givenName": "Morgan"},
                    {"kind": "person", "surname": f"Cowriter{i:03d}", "givenName": "Taylor"},
                ],
                "date": {"status": "published", "date": {"year": 2000 + (i % 25), "month": (i % 12) + 1}},
                "title": [{"kind": "plainWord", "text": "Field"}, {"kind": "plainWord", "text": f"Study{i:03d}"}],
                "containerTitle": "Journal of Coastal Systems",
                "volume": str((i % 30) + 1),
                "issue": str((i % 6) + 1),
                "locator": {"kind": "numericRange", "start": 100 + i, "finish": 105 + i},
                "doi": f"https://doi.org/10.5555/mla9.perf.{i:03d}",
            }
            for i in range(294)
        ]
        records = special_records + bulk_records
        clusters: list[dict[str, object]] = [
            {"id": "c_alv1", "mode": "parenthetical", "items": [{"recordId": "alv1", "locator": {"kind": "single", "page": 12}}]},
            {"id": "c_alv2", "mode": "parenthetical", "items": [{"recordId": "alv2", "locator": {"kind": "single", "page": 34}}]},
            {"id": "c_sma", "mode": "parenthetical", "items": [{"recordId": "sm_a", "locator": {"kind": "single", "page": 10}}]},
            {"id": "c_smb", "mode": "parenthetical", "items": [{"recordId": "sm_b", "locator": {"kind": "single", "page": 20}}]},
            {"id": "c_ctja", "mode": "parenthetical", "items": [{"recordId": "ct_ja", "locator": {"kind": "single", "page": 5}}]},
            {"id": "c_ctjo", "mode": "parenthetical", "items": [{"recordId": "ct_jo", "locator": {"kind": "single", "page": 8}}]},
        ]
        clusters.extend(
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical" if j % 2 == 0 else "narrative",
                "items": [
                    {"recordId": f"r{(293 - (j % 294)):03d}", "locator": {"kind": "single", "page": 10 + (j % 50)}},
                    {"recordId": f"r{(293 - ((j + 7) % 294)):03d}"},
                ],
            }
            for j in range(494)
        )
        plan, cpu_elapsed, wall_elapsed = self._run_timed(
            {"schemaVersion": 1, "style": "mla9", "records": records, "clusters": clusters}
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(bib), 300)
        self.assertEqual(len(rendered), 500)
        self.assertEqual(bib[0]["recordId"], "alv1")
        self.assertEqual(bib[1]["recordId"], "alv2")
        self.assertTrue(bib[1]["plain"].startswith("\u2014\u2014\u2014. "), bib[1]["plain"])
        by_cid = {c["id"]: c["plain"] for c in rendered}
        self.assertEqual(by_cid["c_alv1"], "(Alvarez, Coastal 12)")
        self.assertEqual(by_cid["c_alv2"], "(Alvarez, Tidal 34)")
        self.assertEqual(by_cid["c_sma"], "(A. Smith 10)")
        self.assertEqual(by_cid["c_smb"], "(B. Smith 20)")
        self.assertEqual(by_cid["c_ctja"], "(Jane Carter 5)")
        self.assertEqual(by_cid["c_ctjo"], "(John Carter 8)")
        self.assertLess(cpu_elapsed, 2.0, f"300-record MLA 9th CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"300-record MLA 9th wall time {wall_elapsed:.3f}s")

    def test_1024_item_single_cluster_fast(self) -> None:
        records = [
            {
                "id": f"k{i:02d}",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": f"Writer{i:02d}", "givenName": "Jordan"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": f"Volume{i:02d}"}],
                "publisher": "Example Press",
            }
            for i in range(32)
        ]
        items = [
            {"recordId": f"k{(31 - (i % 32)):02d}", "locator": {"kind": "single", "page": (i % 90) + 1}}
            for i in range(1024)
        ]
        plan, cpu_elapsed, wall_elapsed = self._run_timed(
            {
                "schemaVersion": 1,
                "style": "mla9",
                "records": records,
                "clusters": [{"id": "c_big", "mode": "parenthetical", "items": items}],
            }
        )
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 32)
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(rendered), 1)
        plain = rendered[0]["plain"]
        self.assertTrue(plain.startswith("(Writer31 1; Writer30 2; "), plain[:60])
        self.assertTrue(plain.endswith("; Writer00 34)"), plain[-40:])
        self.assertLess(cpu_elapsed, 2.0, f"1024-item MLA 9th CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"1024-item MLA 9th wall time {wall_elapsed:.3f}s")

    def test_repeated_citations_with_large_unused_fields_fast(self) -> None:
        pad = "   " + ("u" * 8000)
        payload = {
            "schemaVersion": 1,
            "style": "mla9",
            "records": [
                {
                    "id": "rec_heavy",
                    "section": "5.100_book",
                    "creators": [
                        {
                            "kind": "person",
                            "surname": "  Bramwell  ",
                            "givenName": " Nora ",
                        }
                    ],
                    "translators": [{"kind": "person", "surname": pad, "givenName": "Alex"}],
                    "otherContributors": [
                        {
                            "kind": "person",
                            "surname": "Editor",
                            "givenName": "Pat",
                            "role": {"custom": pad},
                        }
                    ],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": "Coastal"}, {"kind": "plainWord", "text": "Notes"}],
                    "version": pad,
                    "number": pad,
                    "volume": pad,
                    "issue": pad,
                    "publisher": pad,
                    "publisherPlace": pad,
                    "location": pad,
                    "institution": pad,
                }
            ],
            "clusters": [
                {
                    "id": f"c{i:03d}",
                    "mode": "parenthetical",
                    "items": [{"recordId": "rec_heavy", "locator": {"kind": "single", "page": 42}}],
                }
                for i in range(400)
            ],
        }
        plan, cpu_elapsed, wall_elapsed = self._run_timed(payload)
        self.assertEqual(plan.get("verdict"), "ready")
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(rendered), 400)
        self.assertEqual(rendered[0]["plain"], "(Bramwell 42)")
        self.assertEqual(rendered[-1]["plain"], "(Bramwell 42)")
        self.assertLess(cpu_elapsed, 2.0, f"Unused-fields MLA 9th CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"Unused-fields MLA 9th wall time {wall_elapsed:.3f}s")

    def test_creator_heavy_record_sorted_with_400_tiny_records_fast(self) -> None:
        heavy_creators = [{"kind": "person", "surname": "Zzzheavy", "givenName": "Nora"}] + [
            {"kind": "person", "surname": "A" * 7000, "givenName": "B" * 7000}
            for _ in range(25)
        ]
        records: list[dict[str, object]] = [
            {
                "id": "heavy",
                "section": "5.100_book",
                "creators": heavy_creators,
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Heavy"}, {"kind": "plainWord", "text": "Record"}],
                "publisher": "Example Press",
            }
        ] + [
            {
                "id": f"t{i:03d}",
                "section": "5.100_book",
                "creators": [{"kind": "person", "surname": f"Author{i:03d}", "givenName": "Pat"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": f"Note{i:03d}"}],
                "publisher": "Example Press",
            }
            for i in range(400)
        ]
        plan, cpu_elapsed, wall_elapsed = self._run_timed(
            {"schemaVersion": 1, "style": "mla9", "records": records, "clusters": []}
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        self.assertEqual(len(bib), 401)
        self.assertEqual(bib[0]["recordId"], "t000")
        self.assertEqual(bib[0]["plain"], "Author000, Pat. Note000. Example Press, 2024.")
        self.assertEqual(bib[399]["recordId"], "t399")
        self.assertEqual(bib[400]["recordId"], "heavy")
        self.assertEqual(bib[400]["plain"], "Zzzheavy, Nora, et al. Heavy Record. Example Press, 2024.")
        self.assertLess(cpu_elapsed, 2.0, f"Creator-heavy sort CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"Creator-heavy sort wall time {wall_elapsed:.3f}s")


if __name__ == "__main__":
    unittest.main()
