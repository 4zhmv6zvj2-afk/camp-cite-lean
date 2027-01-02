#!/usr/bin/env python3
"""Performance & O((N+M) log (N+M)) numbering regression checks for IEEE CLI."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestIEEEPerfBounds(unittest.TestCase):
    def _run_timed(self, payload: dict[str, object]) -> tuple[dict[str, object], float]:
        self.assertTrue(CLI_BIN.is_file(), f"CLI binary missing at {CLI_BIN}; run 'lake build' first")
        raw = json.dumps(payload, ensure_ascii=False)
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(CLI_BIN)],
            input=raw,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=5.0,
            check=False,
        )
        elapsed = time.monotonic() - t0
        self.assertEqual(proc.returncode, 0, f"CLI failed: {proc.stderr}")
        return json.loads(proc.stdout), elapsed

    def test_300_records_500_clusters_citation_order_fast(self) -> None:
        records = [
            {
                "id": f"r{i:03d}",
                "section": "II.M",
                "creators": [
                    {"kind": "person", "surname": f"Author{i:03d}", "initials": "A. B."},
                    {"kind": "person", "surname": f"Coauthor{i:03d}", "initials": "C."},
                ],
                "date": {"status": "published", "date": {"year": 2000 + (i % 25), "month": (i % 12) + 1}},
                "title": [{"kind": "plainWord", "text": f"Signal"}, {"kind": "plainWord", "text": f"study{i:03d}"}],
                "containerTitle": "IEEE Trans. Signal Process.",
                "volume": str((i % 30) + 1),
                "issue": str((i % 6) + 1),
                "locator": {"kind": "numericRange", "start": 100 + i, "finish": 110 + i},
                "doi": f"https://doi.org/10.5555/ieee.perf.{i:03d}",
            }
            for i in range(300)
        ]
        clusters = [
            {
                "id": f"c{j:03d}",
                "mode": "parenthetical" if j % 2 == 0 else "narrative",
                "items": [
                    {"recordId": f"r{(249 - (j % 250)):03d}"},
                    {"recordId": f"r{(249 - ((j + 7) % 250)):03d}"},
                ],
            }
            for j in range(500)
        ]
        plan, elapsed = self._run_timed(
            {"schemaVersion": 1, "style": "ieee", "records": records, "clusters": clusters}
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        rendered = plan.get("renderedClusters", [])
        self.assertEqual(len(bib), 300)
        self.assertEqual(len(rendered), 500)
        self.assertEqual(bib[0]["recordId"], "r249")
        self.assertTrue(bib[0]["plain"].startswith("[1] "), bib[0]["plain"])
        self.assertEqual(bib[1]["recordId"], "r242")
        self.assertTrue(bib[1]["plain"].startswith("[2] "), bib[1]["plain"])
        self.assertEqual(bib[250]["recordId"], "r250")
        self.assertTrue(bib[250]["plain"].startswith("[251] "), bib[250]["plain"])
        self.assertEqual(bib[299]["recordId"], "r299")
        self.assertTrue(bib[299]["plain"].startswith("[300] "), bib[299]["plain"])
        self.assertEqual(rendered[0]["plain"], "[1], [2]")
        self.assertNotIn("\u2013", rendered[0]["plain"])
        self.assertLess(elapsed, 2.0, f"300-record 500-cluster IEEE plan took {elapsed:.3f}s (expected < 2.0s)")

    def test_1024_item_single_cluster_dedup_and_sort_fast(self) -> None:
        records = [
            {
                "id": f"k{i:02d}",
                "section": "II.B",
                "creators": [{"kind": "person", "surname": f"Writer{i:02d}", "initials": "J."}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": f"Volume{i:02d}"}],
                "publisher": "Example Press",
            }
            for i in range(32)
        ]
        items = [
            {"recordId": f"k{(31 - (i % 32)):02d}", "locator": {"kind": "single", "page": ((i // 32) % 4) + 1}}
            for i in range(1024)
        ]
        plan, elapsed = self._run_timed(
            {
                "schemaVersion": 1,
                "style": "ieee",
                "records": records,
                "clusters": [{"id": "c_big", "mode": "parenthetical", "items": items}],
            }
        )
        self.assertEqual(plan.get("verdict"), "ready")
        bib = plan.get("bibliography", [])
        self.assertEqual(len(bib), 32)
        self.assertEqual([entry["recordId"] for entry in bib], [f"k{31 - i:02d}" for i in range(32)])
        self.assertEqual(len(plan.get("renderedClusters", [])), 1)
        expected_cluster = ", ".join(f"[{n}, p. {p}]" for n in range(1, 33) for p in range(1, 5))
        self.assertEqual(plan["renderedClusters"][0]["plain"], expected_cluster)
        self.assertLess(elapsed, 2.0, f"1024-item IEEE cluster took {elapsed:.3f}s (expected < 2.0s)")


if __name__ == "__main__":
    unittest.main()
