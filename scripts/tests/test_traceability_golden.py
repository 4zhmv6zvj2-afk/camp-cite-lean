#!/usr/bin/env python3
"""Negative mutation-killing tests for golden-vector bindings in Gates 9, 9b, and 9c."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Callable

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
TESTS_DIR = Path(__file__).resolve().parent
for p in (str(SCRIPTS), str(TESTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import check_apa7_traceability  # noqa: E402
import check_harvard_au_traceability  # noqa: E402
import check_traceability  # noqa: E402
import test_apa7_traceability as t_apa  # noqa: E402
import test_harvard_au_traceability as t_au  # noqa: E402
import test_traceability as t_ctr  # noqa: E402


def write_golden_file(
    root: Path,
    rel_path: str,
    vectors: list[tuple[str, list[str]]],
) -> Path:
    path = root / rel_path
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schemaVersion": 1,
        "vectors": [
            {
                "name": name,
                "category": "synthetic",
                "input": {
                    "schemaVersion": 1,
                    "records": [{"id": f"r{i}", "section": sec} for i, sec in enumerate(sections)],
                    "clusters": [],
                },
                "expectedVerdict": "ready",
                "expectedClusters": [],
                "expectedBibliography": [],
                "expectedDiagnosticCodes": [],
            }
            for name, sections in vectors
        ],
    }
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return path


def _ctr_setup(root: Path, mutate: Callable[[dict[str, object]], None]) -> list[str]:
    entries = t_ctr._full_valid_entries()
    leaf = entries[2]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/CTR13LeafVectors.json"
    leaf["goldenVectors"] = ["vec_g1_1"]
    mutate(leaf)
    t_ctr._write_fixture(root, entries)
    write_golden_file(
        root,
        "Tests/CTR13LeafVectors.json",
        [("vec_g1_1", ["G1.1"]), ("vec_other", ["G2.1"])],
    )
    errors, _ = check_traceability.validate_traceability(root, strict_freeze=False)
    return errors


def _apa_setup(root: Path, mutate: Callable[[dict[str, object]], None]) -> list[str]:
    entries = t_apa._full_valid_entries()
    leaf = entries[2]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/APAGoldenVectors.json"
    leaf["goldenVectors"] = ["vec_10_1"]
    mutate(leaf)
    t_apa._write_fixture(root, entries)
    write_golden_file(
        root,
        "Tests/APAGoldenVectors.json",
        [("vec_10_1", ["10.1"]), ("vec_other", ["11.4"])],
    )
    errors, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=False)
    return errors


def _au_setup(root: Path, mutate: Callable[[dict[str, object]], None]) -> list[str]:
    entries = t_au._full_valid_entries()
    leaf = entries[1]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/HarvardAUGoldenVectors.json"
    leaf["goldenVectors"] = ["vec_unsw_journal"]
    mutate(leaf)
    t_au._write_fixture(root, entries)
    write_golden_file(
        root,
        "Tests/HarvardAUGoldenVectors.json",
        [("vec_unsw_journal", ["unsw_journal"]), ("vec_other", ["aglc_case"])],
    )
    errors, _ = check_harvard_au_traceability.validate_traceability(root, strict_freeze=False)
    return errors


VALIDATORS: tuple[tuple[str, Callable[[Path, Callable[[dict[str, object]], None]], list[str]], str], ...] = (
    ("ctr13", _ctr_setup, "Tests/CTR13LeafVectors.json"),
    ("apa7", _apa_setup, "Tests/APAGoldenVectors.json"),
    ("harvard_au", _au_setup, "Tests/HarvardAUGoldenVectors.json"),
)


class TestTraceabilityGoldenVectors(unittest.TestCase):
    def test_valid_golden_backed_leaf_passes(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda _leaf: None)
                self.assertEqual(errors, [], f"{label}: {errors}")

    def test_rejects_missing_golden_file(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(
                    Path(tmp),
                    lambda leaf: leaf.__setitem__("goldenFile", "Tests/DoesNotExist.json"),
                )
                self.assertTrue(any("does not exist" in e for e in errors), f"{label}: {errors}")

    def test_rejects_golden_vectors_without_golden_file(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda leaf: leaf.__setitem__("goldenFile", None))
                self.assertTrue(any("goldenFile" in e for e in errors), f"{label}: {errors}")

    def test_rejects_golden_file_traversal_outside_and_absolute(self) -> None:
        bad_paths = (
            ("traversal", "Tests/../contracts/ctr13-traceability.json", "traversal"),
            ("outside_tests", "contracts/ctr13-traceability.json", "Tests/"),
            ("absolute", "/etc/passwd", "absolute"),
        )
        for label, runner, _ in VALIDATORS:
            for case, bad_path, needle in bad_paths:
                with self.subTest(style=label, case=case), tempfile.TemporaryDirectory() as tmp:
                    errors = runner(Path(tmp), lambda leaf: leaf.__setitem__("goldenFile", bad_path))
                    self.assertTrue(any(needle in e for e in errors), f"{label}/{case}: {errors}")

    def test_rejects_golden_file_symlink_escape(self) -> None:
        for label, runner, golden_rel in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as ext:
                root = Path(tmp)
                escaped = Path(ext) / "Escape.json"
                escaped.write_text('{"schemaVersion": 1, "vectors": []}\n', encoding="utf-8")

                def _swap_with_symlink(leaf: dict[str, object]) -> None:
                    leaf["goldenFile"] = "Tests/LinkVectors.json"
                    link = root / "Tests" / "LinkVectors.json"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(escaped)

                errors = runner(root, _swap_with_symlink)
                self.assertTrue(any("symlink" in e for e in errors), f"{label}: {errors}")

    def test_rejects_unknown_golden_vector_name(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(
                    Path(tmp),
                    lambda leaf: leaf.__setitem__("goldenVectors", ["nonexistent_vector"]),
                )
                self.assertTrue(
                    any("nonexistent_vector" in e for e in errors), f"{label}: {errors}"
                )

    def test_rejects_leaf_golden_vector_section_mismatch(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(
                    Path(tmp),
                    lambda leaf: leaf.__setitem__("goldenVectors", ["vec_other"]),
                )
                self.assertTrue(
                    any("vec_other" in e and "section" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_implemented_leaf_with_neither_proof_nor_golden(self) -> None:
        for label, runner, _ in VALIDATORS:
            with self.subTest(style=label, mode="non_strict"), tempfile.TemporaryDirectory() as tmp:
                def _clear_all(leaf: dict[str, object]) -> None:
                    leaf["proofModule"] = None
                    leaf["proofNames"] = []
                    leaf["goldenFile"] = None
                    leaf["goldenVectors"] = []

                errors = runner(Path(tmp), _clear_all)
                self.assertTrue(
                    any("proofModule" in e and "goldenFile" in e for e in errors),
                    f"{label}: {errors}",
                )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = t_apa._full_valid_entries()
            entries[2]["proofModule"] = None
            entries[2]["proofNames"] = []
            entries[2]["goldenFile"] = "Tests/APAGoldenVectors.json"
            entries[2]["goldenVectors"] = []
            t_apa._write_fixture(root, entries)
            write_golden_file(root, "Tests/APAGoldenVectors.json", [("vec_10_1", ["10.1"])])
            strict_errors, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("10.1" in e for e in strict_errors), strict_errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = t_au._full_valid_entries()
            entries[1]["proofModule"] = None
            entries[1]["proofNames"] = []
            entries[1]["goldenFile"] = "Tests/HarvardAUGoldenVectors.json"
            entries[1]["goldenVectors"] = []
            t_au._write_fixture(root, entries)
            write_golden_file(
                root, "Tests/HarvardAUGoldenVectors.json", [("vec_unsw_journal", ["unsw_journal"])]
            )
            strict_errors, _ = check_harvard_au_traceability.validate_traceability(
                root, strict_freeze=True
            )
            self.assertTrue(any("unsw_journal" in e for e in strict_errors), strict_errors)


if __name__ == "__main__":
    unittest.main()
