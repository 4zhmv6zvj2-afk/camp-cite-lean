#!/usr/bin/env python3
"""Performance & O((N+M) log (N+M)) numbering regression checks for Vancouver CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestVancouverPerfBounds(unittest.TestCase):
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

    def test_300_records_500_clusters_with_personal_comm_fast(self) -> None:
        records: list[dict[str, object]] = [
            {
                "id": f"r{i:03d}",
                "section": "CM01",
                "creators": [
                    {"kind": "person", "surname": f"Author{i:03d}", "initials": "A. B."},
                    {"kind": "person", "surname": f"Coauthor{i:03d}", "initials": "C."},
                ],
                "date": {"status": "published", "date": {"year": 2000 + (i % 25), "month": (i % 12) + 1}},
                "title": [{"kind": "plainWord", "text": "Clinical"}, {"kind": "plainWord", "text": f"study{i:03d}"}],
                "containerTitle": "J Med Syst",
                "volume": str((i % 30) + 1),
                "issue": str((i % 6) + 1),
                "locator": {"kind": "numericRange", "start": 100 + i, "finish": 105 + i},
                "doi": f"https://doi.org/10.5555/vancouver.perf.{i:03d}",
            }
            for i in range(300)
        ]
        records.append(
            {
                "id": "pc001",
                "section": "CM13",
                "creators": [{"kind": "person", "surname": "Clinician", "initials": "D."}],
                "date": {"status": "published", "date": {"year": 2024, "month": 6, "day": 12}},
            }
        )
        clusters = [
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical" if j % 2 == 0 else "narrative",
                "items": (
                    [{"recordId": "pc001"}] if j == 0 else []
                )
                + [
                    {"recordId": f"r{(249 - (j % 250)):03d}"},
                    {"recordId": f"r{(249 - ((j + 7) % 250)):03d}"},
                ],
            }
            for j in range(500)
        ]
        plan, cpu_elapsed, wall_elapsed = self._run_timed(
            {"schemaVersion": 1, "style": "vancouver", "records": records, "clusters": clusters}
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(bib), 300)
        self.assertEqual(len(rendered), 500)
        self.assertEqual(bib[0]["recordId"], "r249")
        self.assertTrue(bib[0]["plain"].startswith("1. "), bib[0]["plain"])
        self.assertEqual(bib[1]["recordId"], "r242")
        self.assertTrue(bib[1]["plain"].startswith("2. "), bib[1]["plain"])
        self.assertEqual(bib[299]["recordId"], "r299")
        self.assertTrue(bib[299]["plain"].startswith("300. "), bib[299]["plain"])
        self.assertNotIn("pc001", {e["recordId"] for e in bib})
        self.assertEqual(rendered[0]["plain"], "(1,2; Clinician D, personal communication, 2024 Jun 12)")
        self.assertLess(cpu_elapsed, 2.0, f"300-record Vancouver CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"300-record Vancouver wall time {wall_elapsed:.3f}s")

    def test_1024_item_single_cluster_dedup_sort_and_range_collapse_fast(self) -> None:
        records = [
            {
                "id": f"k{i:02d}",
                "section": "CM02",
                "creators": [{"kind": "person", "surname": f"Writer{i:02d}", "initials": "J."}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": f"Volume{i:02d}"}],
                "publisher": "Example Press",
            }
            for i in range(32)
        ]
        items = [{"recordId": f"k{(31 - (i % 32)):02d}"} for i in range(1024)]
        plan, cpu_elapsed, wall_elapsed = self._run_timed(
            {
                "schemaVersion": 1,
                "style": "vancouver",
                "records": records,
                "clusters": [{"id": "c_big", "mode": "parenthetical", "items": items}],
            }
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        self.assertEqual(len(bib), 32)
        self.assertEqual([entry["recordId"] for entry in bib], [f"k{31 - i:02d}" for i in range(32)])
        self.assertEqual(len(plan.get("renderedClusters", [])), 1)
        self.assertEqual(plan["renderedClusters"][0]["plain"], "(1-32)")
        self.assertLess(cpu_elapsed, 2.0, f"1024-item Vancouver CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"1024-item Vancouver wall time {wall_elapsed:.3f}s")

    def test_repeated_cm13_with_large_unused_fields_fast(self) -> None:
        pad = "   " + ("u" * 8000)
        unused_fields = {
            "translatedTitle": pad,
            "originalLanguage": pad,
            "edition": pad,
            "series": pad,
            "volume": pad,
            "issue": pad,
            "partLabel": pad,
            "supplement": pad,
            "articleNumber": pad,
            "publisher": pad,
            "publisherPlace": pad,
            "institution": pad,
            "eventName": pad,
            "eventLocation": pad,
            "reportNumber": pad,
            "patentNumber": pad,
            "patentCountry": pad,
            "degreeType": pad,
            "medium": pad,
            "version": pad,
            "repository": pad,
            "legalCitation": pad,
            "sectionColumn": pad,
            "scale": pad,
            "extent": pad,
            "pmid": pad,
            "pmcid": pad,
        }
        payload = {
            "schemaVersion": 1,
            "style": "vancouver",
            "records": [
                {
                    "id": "pc_heavy",
                    "section": "CM13",
                    "creators": [
                        {
                            "kind": "person",
                            "surname": "  Bramwell  ",
                            "initials": " N. R. ",
                        }
                    ],
                    "translators": [{"kind": "person", "surname": pad, "initials": "T."}],
                    "date": {"status": "published", "date": {"year": 2024, "month": 6, "day": 12}},
                    "note": "  email.  ",
                    **unused_fields,
                }
            ],
            "clusters": [
                {"id": f"c{i:03d}", "mode": "parenthetical", "items": [{"recordId": "pc_heavy"}]}
                for i in range(400)
            ],
        }
        plan, cpu_elapsed, wall_elapsed = self._run_timed(payload)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(plan.get("bibliography"), [])
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(rendered), 400)
        expected = "(Bramwell NR, personal communication, 2024 Jun 12, email)"
        self.assertEqual(rendered[0]["plain"], expected)
        self.assertEqual(rendered[-1]["plain"], expected)
        self.assertLess(cpu_elapsed, 2.0, f"CM13 unused-fields CPU time {cpu_elapsed:.3f}s")
        self.assertLess(wall_elapsed, 2.0, f"CM13 unused-fields wall time {wall_elapsed:.3f}s")


if __name__ == "__main__":
    unittest.main()
