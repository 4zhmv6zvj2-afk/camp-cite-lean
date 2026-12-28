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

    def test_300_record_apa7_bibliography_and_colliding_et_al_fast(self) -> None:
        records = []
        clusters = []
        for i in range(300):
            if i < 40:
                creators = [
                    {"kind": "person", "surname": "Smith", "initials": "J."},
                    {"kind": "person", "surname": f"Coauthor{i:02d}", "initials": "A."},
                    {"kind": "person", "surname": "Brown", "initials": "B."},
                    {"kind": "person", "surname": "White", "initials": "C."},
                ]
                year = 2024
            else:
                creators = [{"kind": "person", "surname": f"Writer{i:03d}", "initials": "M."}]
                year = 2000 + (i % 25)
            records.append(
                {
                    "id": f"a{i:03d}",
                    "section": "10.1",
                    "creators": creators,
                    "date": {"status": "published", "date": {"year": year}},
                    "title": [{"kind": "plainWord", "text": f"Study{i:03d}"}],
                    "containerTitle": "Journal of Marine Science",
                    "volume": str((i % 20) + 1),
                    "doi": f"https://doi.org/10.5555/apa.perf.{i:03d}",
                }
            )
            if i < 50:
                clusters.append(
                    {
                        "id": f"ac{i:03d}",
                        "mode": "parenthetical",
                        "items": [{"recordId": f"a{i:03d}"}, {"recordId": f"a{(i + 1) % 300:03d}"}],
                    }
                )
        plan, elapsed = self._run_timed(
            {"schemaVersion": 1, "style": "apa7", "records": records, "clusters": clusters}
        )
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 300)
        self.assertEqual(len(plan.get("renderedClusters", [])), 50)
        self.assertLess(elapsed, 2.0, f"300-record APA7 plan took {elapsed:.3f}s (expected < 2.0s)")

    def test_apa7_intext_only_large_genre_rejected_output_too_large(self) -> None:
        if not CLI_BIN.exists():
            self.skipTest(f"CLI binary not built at {CLI_BIN}")
        payload = {
            "schemaVersion": 1,
            "style": "apa7",
            "records": [
                {
                    "id": "pc1",
                    "section": "10.2",
                    "creators": [{"kind": "person", "surname": "Robbins", "initials": "E."}],
                    "date": {"status": "published", "date": {"year": 2024, "month": 1, "day": 4}},
                    "genre": "g" * 10000,
                    "inTextOnly": True,
                }
            ],
            "clusters": [
                {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": "pc1"}]}
                for i in range(80)
            ],
        }
        proc = subprocess.run(
            [str(CLI_BIN)],
            input=json.dumps(payload, ensure_ascii=False),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=5.0,
            check=False,
        )
        self.assertEqual(proc.returncode, 2, f"expected exit 2, got {proc.returncode}: {proc.stdout}")
        err = json.loads(proc.stderr)
        self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")

    def test_apa7_large_legal_citation_and_handle_rejected_output_too_large(self) -> None:
        if not CLI_BIN.exists():
            self.skipTest(f"CLI binary not built at {CLI_BIN}")
        for label, rec in (
            (
                "legalCitation",
                {
                    "id": "leg1",
                    "section": "11.5",
                    "legalCitation": "C" * 10000,
                },
            ),
            (
                "handle",
                {
                    "id": "soc1",
                    "section": "10.15",
                    "handle": "h" * 10000,
                    "date": {"status": "published", "date": {"year": 2024}},
                },
            ),
            (
                "otherContributors",
                {
                    "id": "av1",
                    "section": "10.12_film",
                    "otherContributors": [
                        {"kind": "person", "surname": "D" * 10000, "initials": "A.", "role": {"custom": "director"}}
                    ],
                    "date": {"status": "published", "date": {"year": 2024}},
                },
            ),
            (
                "editors",
                {
                    "id": "ed1",
                    "section": "10.2",
                    "editors": [
                        {"kind": "person", "surname": "E" * 10000, "initials": "A."}
                    ],
                    "date": {"status": "published", "date": {"year": 2024}},
                },
            ),
            (
                "publisher",
                {
                    "id": "wp1",
                    "section": "10.16",
                    "publisher": "P" * 10000,
                    "date": {"status": "published", "date": {"year": 2024}},
                },
            ),
        ):
            with self.subTest(field=label):
                payload = {
                    "schemaVersion": 1,
                    "style": "apa7",
                    "records": [rec],
                    "clusters": [
                        {"id": f"c{i}", "mode": "parenthetical", "items": [{"recordId": rec["id"]}]}
                        for i in range(80)
                    ],
                }
                proc = subprocess.run(
                    [str(CLI_BIN)],
                    input=json.dumps(payload, ensure_ascii=False),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    timeout=5.0,
                    check=False,
                )
                self.assertEqual(proc.returncode, 2, f"{label}: expected exit 2, got {proc.returncode}")
                err = json.loads(proc.stderr)
                self.assertEqual(err.get("error"), "OUTPUT_TOO_LARGE")

    def test_apa7_long_legal_citation_and_near_matching_court_fast(self) -> None:
        long_cit = ("a" * 12000) + "b"
        near_court = ("a" * 4000) + "c"
        records = []
        for i in range(12):
            if i % 2 == 0:
                records.append(
                    {
                        "id": f"lc{i}",
                        "section": "11.4",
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
                        "section": "11.5",
                        "title": [{"kind": "plainWord", "text": f"Act{i}"}],
                        "legalCitation": long_cit,
                        "jurisdiction": near_court,
                        "date": {"status": "published", "date": {"year": 2024}},
                    }
                )
        plan, elapsed = self._run_timed({"schemaVersion": 1, "style": "apa7", "records": records, "clusters": []})
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 12)
        self.assertLess(elapsed, 2.0, f"Long legal KMP check took {elapsed:.3f}s (expected < 2.0s)")

    def test_apa7_500_descriptors_fast(self) -> None:
        records = [
            {
                "id": "d500",
                "section": "10.15",
                "creators": [{"kind": "organisation", "name": "Coastal Observatory"}],
                "date": {"status": "published", "date": {"year": 2024, "month": 5, "day": 14}},
                "title": [{"kind": "plainWord", "text": "Update"}],
                "descriptors": [f"Tag {i:03d}" for i in range(500)],
                "containerTitle": "X",
                "url": "https://example.org/status/500",
            }
        ]
        plan, elapsed = self._run_timed({"schemaVersion": 1, "style": "apa7", "records": records, "clusters": []})
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 1)
        self.assertLess(elapsed, 2.0, f"500-descriptor format took {elapsed:.3f}s (expected < 2.0s)")

    def test_apa7_300_mixed_role_audiovisual_contributors_fast(self) -> None:
        roles = ["writer", "director", "producer", "executive_producer"]
        contribs = [
            {
                "kind": "person",
                "surname": f"Creator{i % 150:03d}",
                "initials": "A.",
                "role": {"custom": roles[i % len(roles)]},
            }
            for i in range(300)
        ]
        records = [
            {
                "id": "av300",
                "section": "10.12_tv_episode",
                "otherContributors": contribs,
                "date": {"status": "published", "date": {"year": 2024, "month": 5, "day": 14}},
                "title": [{"kind": "plainWord", "text": "Episode"}, {"kind": "plainWord", "text": "one"}],
                "partLabel": "Season 1, Episode 1",
                "containerTitle": "Tidewater",
                "publisher": "Beacon Television",
            }
        ]
        plan, elapsed = self._run_timed({"schemaVersion": 1, "style": "apa7", "records": records, "clusters": []})
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 1)
        self.assertLess(elapsed, 2.0, f"300-contributor AV format took {elapsed:.3f}s (expected < 2.0s)")

    def test_apa7_16000_digit_volume_completes_fast(self) -> None:
        records = [
            {
                "id": f"v{i}",
                "section": "10.1",
                "creators": [{"kind": "person", "surname": "Patel", "initials": "R."}],
                "date": {"status": "published", "date": {"year": 2024}},
                "title": [{"kind": "plainWord", "text": "Volume"}, {"kind": "plainWord", "text": "check"}],
                "containerTitle": "Marine Review",
                "volume": ("9" * 15999) + str(i),
            }
            for i in range(2)
        ]
        plan, elapsed = self._run_timed({"schemaVersion": 1, "style": "apa7", "records": records, "clusters": []})
        self.assertEqual(plan.get("verdict"), "ready")
        self.assertEqual(len(plan.get("bibliography", [])), 2)
        self.assertLess(elapsed, 2.0, f"16000-digit volume sort took {elapsed:.3f}s (expected < 2.0s)")


if __name__ == "__main__":
    unittest.main()
