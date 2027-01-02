#!/usr/bin/env python3
"""Performance & O((N+M) log (N+M)) static-BST notes / Schwartzian sort checks for Chicago 18th CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestChicago18PerfBounds(unittest.TestCase):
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

    def test_nb_300_records_500_clusters_static_bst_firstpos_fast(self) -> None:
        records = [
            {
                "id": f"r{i:03d}",
                "section": "ch14_journal",
                "creators": [
                    {"kind": "person", "surname": f"Writer{i:03d}", "givenName": "Morgan"},
                    {"kind": "person", "surname": f"Cowriter{i:03d}", "givenName": "Taylor"},
                ],
                "date": {"status": "published", "date": {"year": 2000 + (i % 25), "month": (i % 12) + 1}},
                "title": [{"kind": "plainWord", "text": "Field"}, {"kind": "plainWord", "text": f"Study{i:03d}"}],
                "shortTitle": [{"kind": "plainWord", "text": f"Study{i:03d}"}],
                "containerTitle": "Journal of Coastal Systems",
                "volume": str((i % 30) + 1),
                "issue": str((i % 6) + 1),
                "locator": {"kind": "numericRange", "start": 100 + i, "finish": 105 + i},
                "doi": f"https://doi.org/10.5555/example.ch18.perf.{i:03d}",
            }
            for i in range(300)
        ]
        clusters = [
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical",
                "items": [{"recordId": f"r{j % 300:03d}", "locator": {"kind": "single", "page": 10 + (j % 50)}}],
            }
            for j in range(500)
        ]
        plan, cpu_s, wall_s = self._run_timed(
            {"schemaVersion": 1, "style": "chicago_nb", "records": records, "clusters": clusters}
        )
        self.assertEqual(plan["verdict"], "ready")
        self.assertEqual(len(plan["renderedClusters"]), 500)
        self.assertEqual(len(plan["notes"]), 500)
        self.assertEqual(len(plan["bibliography"]), 300)
        self.assertEqual(plan["notes"][0]["number"], 1)
        self.assertEqual(plan["notes"][499]["number"], 500)
        # First occurrence of r000 is full note; repeat at index 300 is shortened note (no Ibid.).
        self.assertIn("Journal of Coastal Systems", plan["notes"][0]["plain"])
        self.assertNotIn("Journal of Coastal Systems", plan["notes"][300]["plain"])
        self.assertIn("Writer000 and Cowriter000", plan["notes"][300]["plain"])
        self.assertNotIn("Ibid", plan["notes"][300]["plain"])
        self.assertLess(wall_s, 2.0, f"NB 300x500 took wall={wall_s:.3f}s")
        self.assertLess(cpu_s, 2.0, f"NB 300x500 took cpu={cpu_s:.3f}s")

    def test_ad_300_records_500_clusters_suffix_disambiguation_fast(self) -> None:
        special = [
            {
                "id": "sm_a",
                "section": "ch14_book",
                "creators": [{"kind": "person", "surname": "Smith", "givenName": "Jane"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Alpha"}, {"kind": "plainWord", "text": "Logic"}],
                "publisher": "Example Press",
            },
            {
                "id": "sm_b",
                "section": "ch14_book",
                "creators": [{"kind": "person", "surname": "Smith", "givenName": "Jane"}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Beta"}, {"kind": "plainWord", "text": "Logic"}],
                "publisher": "Example Press",
            },
        ]
        bulk = [
            {
                "id": f"r{i:03d}",
                "section": "ch14_book",
                "creators": [{"kind": "person", "surname": f"Author{i:03d}", "givenName": "Alex"}],
                "date": {"status": "published", "date": {"year": 2000 + (i % 25)}},
                "title": [{"kind": "plainWord", "text": "Monograph"}, {"kind": "plainWord", "text": f"Item{i:03d}"}],
                "publisher": "Example Press",
            }
            for i in range(298)
        ]
        clusters = [
            {"id": "c_sma", "mode": "parenthetical", "items": [{"recordId": "sm_a", "locator": {"kind": "single", "page": 12}}]},
            {"id": "c_smb", "mode": "narrative", "items": [{"recordId": "sm_b", "locator": {"kind": "single", "page": 34}}]},
        ] + [
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical" if j % 2 == 0 else "narrative",
                "items": [{"recordId": f"r{j % 298:03d}"}],
            }
            for j in range(498)
        ]
        plan, cpu_s, wall_s = self._run_timed(
            {"schemaVersion": 1, "style": "chicago_ad", "records": special + bulk, "clusters": clusters}
        )
        self.assertEqual(plan["verdict"], "ready")
        self.assertNotIn("notes", plan)
        self.assertEqual(plan["renderedClusters"][0]["plain"], "(Smith 2024a, 12)")
        self.assertEqual(plan["renderedClusters"][1]["plain"], "Smith (2024b, 34)")
        self.assertEqual(len(plan["bibliography"]), 300)
        self.assertLess(wall_s, 2.0, f"AD 300x500 took wall={wall_s:.3f}s")
        self.assertLess(cpu_s, 2.0, f"AD 300x500 took cpu={cpu_s:.3f}s")

    def test_1024_item_single_cluster_and_large_unused_fields_fast(self) -> None:
        # 1024 items in one NB cluster citing a record with large unused fields (no per-item re-normalization).
        records = [
            {
                "id": "r_heavy",
                "section": "ch14_book",
                "creators": [
                    {"kind": "person", "surname": "Kerr", "givenName": "Hannah", "role": {"custom": "x" * 200}}
                ],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Short"}, {"kind": "plainWord", "text": "Work"}],
                "publisher": "Example Press",
                "publisherPlace": "P" * 4000,
                "note": "N" * 4000,
            }
        ]
        nb_payload = {
            "schemaVersion": 1,
            "style": "chicago_nb",
            "records": records,
            "clusters": [
                {
                    "id": "c_big",
                    "mode": "parenthetical",
                    "items": [{"recordId": "r_heavy", "locator": {"kind": "single", "page": (i % 90) + 1}} for i in range(1024)],
                }
            ],
        }
        plan_nb, cpu_nb, wall_nb = self._run_timed(nb_payload)
        self.assertEqual(plan_nb["verdict"], "ready")
        self.assertEqual(len(plan_nb["notes"]), 1)
        self.assertIn("Hannah Kerr", plan_nb["notes"][0]["plain"])
        self.assertNotIn("P" * 20, plan_nb["notes"][0]["plain"])
        self.assertLess(wall_nb, 2.0, f"NB 1024-item cluster took wall={wall_nb:.3f}s")
        self.assertLess(cpu_nb, 2.0, f"NB 1024-item cluster took cpu={cpu_nb:.3f}s")

    def test_creator_heavy_schwartzian_sort_fast(self) -> None:
        records = [
            {
                "id": f"m{i:03d}",
                "section": "ch14_journal",
                "creators": [
                    {"kind": "person", "surname": f"Team{99 - i:02d}Member{k:02d}", "givenName": f"Given{k:02d}"}
                    for k in range(20)
                ],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Collaborative"}, {"kind": "plainWord", "text": f"Paper{i:03d}"}],
                "containerTitle": "Journal of Large Teams",
                "volume": "14",
                "issue": "2",
            }
            for i in range(100)
        ]
        plan, cpu_s, wall_s = self._run_timed(
            {"schemaVersion": 1, "style": "chicago_ad", "records": records, "clusters": []}
        )
        self.assertEqual(plan["verdict"], "ready")
        self.assertEqual(len(plan["bibliography"]), 100)
        # m099 has Team00Member00 -> sorts first alphabetically; 20 authors truncated to first 3 + ", et al."
        self.assertEqual(plan["bibliography"][0]["recordId"], "m099")
        self.assertIn("et al.", plan["bibliography"][0]["plain"])
        self.assertLess(wall_s, 2.0, f"Creator-heavy sort took wall={wall_s:.3f}s")
        self.assertLess(cpu_s, 2.0, f"Creator-heavy sort took cpu={cpu_s:.3f}s")


if __name__ == "__main__":
    unittest.main()
