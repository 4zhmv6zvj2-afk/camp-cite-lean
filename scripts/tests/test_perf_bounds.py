#!/usr/bin/env python3
"""Performance & throughput regression checks for camp-cite-cli."""

from __future__ import annotations

import json
import subprocess
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CLI_BIN = ROOT / ".lake" / "build" / "bin" / "camp-cite-cli"


class TestCliPerfBounds(unittest.TestCase):
    def _run_timed(self, payload: dict) -> tuple[dict, float]:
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
            timeout=5.0,
            check=False,
        )
        elapsed = time.monotonic() - t0
        self.assertEqual(proc.returncode, 0, f"CLI failed: {proc.stderr}")
        return json.loads(proc.stdout), elapsed

    def test_300_record_bibliography_and_same_author_cluster_fast(self) -> None:
        records = []
        clusters = []
        for i in range(300):
            surname = "Avery" if i < 40 else f"Author{i:03d}"
            records.append(
                {
                    "id": f"r{i:03d}",
                    "section": "G1.1",
                    "creators": [{"kind": "person", "surname": surname, "initials": "J."}],
                    "date": {"status": "published", "date": {"year": 2000 + (i % 25)}},
                    "title": [{"kind": "plainWord", "text": f"Study{i:03d}"}],
                    "publisher": "Northbridge Press",
                }
            )
            if i < 50:
                clusters.append(
                    {"id": f"c{i:03d}", "mode": "parenthetical", "items": [{"recordId": f"r{i:03d}"}]}
                )
        plan, elapsed = self._run_timed({"schemaVersion": 1, "records": records, "clusters": clusters})
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 300)
        self.assertEqual(len(plan.get("renderedClusters", [])), 50)
        self.assertLess(elapsed, 2.0, f"300-record plan took {elapsed:.3f}s (expected < 2.0s)")

    def test_140kb_multistring_json_parses_fast(self) -> None:
        records = []
        filler = "coastal " * 40
        for i in range(250):
            records.append(
                {
                    "id": f"s{i:03d}",
                    "section": "G2.1",
                    "creators": [{"kind": "person", "surname": f"Writer{i:03d}", "initials": "M."}],
                    "date": {"status": "published", "date": {"year": 2024}},
                    "title": [{"kind": "plainWord", "text": f"{filler.strip()} {i}"}],
                    "containerTitle": "Journal of Applied Methods",
                    "volume": "10",
                    "doi": f"https://doi.org/10.5555/perf.{i:03d}",
                }
            )
        payload = {"schemaVersion": 1, "records": records, "clusters": []}
        self.assertGreater(len(json.dumps(payload)), 130_000)
        plan, elapsed = self._run_timed(payload)
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 250)
        self.assertLess(elapsed, 2.0, f"140 KB JSON plan took {elapsed:.3f}s (expected < 2.0s)")


if __name__ == "__main__":
    unittest.main()
