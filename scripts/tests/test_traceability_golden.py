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
import run_gates  # noqa: E402
import test_apa7_traceability as t_apa  # noqa: E402
import test_harvard_au_traceability as t_au  # noqa: E402
import test_traceability as t_ctr  # noqa: E402


def write_golden_file(
    root: Path,
    rel_path: str,
    vectors: list[tuple[str, list[str]]],
    style: str | None = None,
) -> Path:
    path = root / rel_path
    path.parent.mkdir(parents=True, exist_ok=True)
    vec_objs = []
    for name, sections in vectors:
        inp: dict[str, object] = {
            "schemaVersion": 1,
            "records": [{"id": f"r{i}", "section": sec} for i, sec in enumerate(sections)],
            "clusters": [],
        }
        if style is not None:
            inp["style"] = style
        vec_objs.append(
            {
                "name": name,
                "category": "synthetic",
                "input": inp,
                "expectedVerdict": "ready",
                "expectedClusters": [],
                "expectedBibliography": [],
                "expectedDiagnosticCodes": [],
            }
        )
    path.write_text(json.dumps({"schemaVersion": 1, "vectors": vec_objs}, indent=2), encoding="utf-8")
    return path


def _ctr_setup(
    root: Path,
    mutate: Callable[[dict[str, object]], None],
    write_golden: bool = True,
    golden_style: str | None = None,
) -> list[str]:
    entries = t_ctr._full_valid_entries()
    leaf = entries[2]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/CTR13LeafVectors.json"
    leaf["goldenVectors"] = ["vec_g1_1"]
    mutate(leaf)
    t_ctr._write_fixture(root, entries)
    if write_golden:
        write_golden_file(
            root,
            "Tests/CTR13LeafVectors.json",
            [("vec_g1_1", ["G1.1"]), ("vec_other", ["G2.1"])],
            style=golden_style,
        )
    errors, _ = check_traceability.validate_traceability(root, strict_freeze=False)
    return errors


def _apa_setup(
    root: Path,
    mutate: Callable[[dict[str, object]], None],
    write_golden: bool = True,
    golden_style: str | None = "apa7",
) -> list[str]:
    entries = t_apa._full_valid_entries()
    leaf = entries[2]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/APAGoldenVectors.json"
    leaf["goldenVectors"] = ["vec_10_1"]
    mutate(leaf)
    t_apa._write_fixture(root, entries)
    if write_golden:
        write_golden_file(
            root,
            "Tests/APAGoldenVectors.json",
            [("vec_10_1", ["10.1"]), ("vec_other", ["11.4"])],
            style=golden_style,
        )
    errors, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=False)
    return errors


def _au_setup(
    root: Path,
    mutate: Callable[[dict[str, object]], None],
    write_golden: bool = True,
    golden_style: str | None = "harvard_au",
) -> list[str]:
    entries = t_au._full_valid_entries()
    leaf = entries[1]
    leaf["proofModule"] = None
    leaf["proofNames"] = []
    leaf["goldenFile"] = "Tests/HarvardAUGoldenVectors.json"
    leaf["goldenVectors"] = ["vec_unsw_journal"]
    mutate(leaf)
    t_au._write_fixture(root, entries)
    if write_golden:
        write_golden_file(
            root,
            "Tests/HarvardAUGoldenVectors.json",
            [("vec_unsw_journal", ["unsw_journal"]), ("vec_other", ["aglc_case"])],
            style=golden_style,
        )
    errors, _ = check_harvard_au_traceability.validate_traceability(root, strict_freeze=False)
    return errors


VALIDATORS = (
    ("ctr13", _ctr_setup, "Tests/CTR13LeafVectors.json", "G1.1", "vec_g1_1"),
    ("apa7", _apa_setup, "Tests/APAGoldenVectors.json", "10.1", "vec_10_1"),
    ("harvard_au", _au_setup, "Tests/HarvardAUGoldenVectors.json", "unsw_journal", "vec_unsw_journal"),
)


class TestTraceabilityGoldenVectors(unittest.TestCase):
    def test_valid_golden_backed_leaf_passes(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda _leaf: None)
                self.assertEqual(errors, [], f"{label}: {errors}")

    def test_allowed_golden_files_are_executed_by_run_gates(self) -> None:
        steps = run_gates._build_steps(sys.executable)
        executed: set[str] = set()
        for _label, cmd, _hint in steps:
            if len(cmd) >= 2 and cmd[1] == "scripts/check_core_golden_vectors.py":
                if "--vectors" in cmd:
                    executed.add(cmd[cmd.index("--vectors") + 1])
                else:
                    executed.add("Tests/CoreGoldenVectors.json")
        for mod in (check_traceability, check_apa7_traceability, check_harvard_au_traceability):
            self.assertTrue(hasattr(mod, "ALLOWED_GOLDEN_FILES"), mod.__name__)
            for rel in mod.ALLOWED_GOLDEN_FILES:
                self.assertIn(rel, executed, f"{mod.__name__} allowlists unexecuted file {rel}")

    def test_rejects_missing_golden_file(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda _leaf: None, write_golden=False)
                self.assertTrue(any("does not exist" in e for e in errors), f"{label}: {errors}")

    def test_rejects_unallowlisted_golden_file(self) -> None:
        for label, runner, _, sec_id, vec_name in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                style = None if label == "ctr13" else label
                write_golden_file(root, "Tests/UnexecutedStub.json", [(vec_name, [sec_id])], style=style)
                errors = runner(
                    root,
                    lambda leaf: leaf.__setitem__("goldenFile", "Tests/UnexecutedStub.json"),
                )
                self.assertTrue(any("not in allowed golden files" in e for e in errors), f"{label}: {errors}")

    def test_rejects_cross_style_golden_vector(self) -> None:
        bad_cases = (
            ("ctr13", _ctr_setup, "apa7"),
            ("ctr13", _ctr_setup, "harvard_au"),
            ("apa7", _apa_setup, "harvard_au"),
            ("apa7", _apa_setup, None),
            ("harvard_au", _au_setup, "apa7"),
            ("harvard_au", _au_setup, None),
        )
        for label, runner, wrong_style in bad_cases:
            with self.subTest(style=label, wrong_style=wrong_style), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda _leaf: None, golden_style=wrong_style)
                self.assertTrue(any("has style" in e and "expected" in e for e in errors), f"{label}: {errors}")

    def test_rejects_golden_vectors_without_golden_file(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(Path(tmp), lambda leaf: leaf.__setitem__("goldenFile", None))
                self.assertTrue(
                    any("lists goldenVectors" in e and "without a 'goldenFile'" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_golden_file_traversal_outside_and_absolute(self) -> None:
        bad_paths = (
            ("traversal", "Tests/../contracts/ctr13-traceability.json", "traversal"),
            ("outside_tests", "contracts/ctr13-traceability.json", "Tests/"),
            ("absolute", "/etc/passwd", "absolute"),
        )
        for label, runner, _, _, _ in VALIDATORS:
            for case, bad_path, needle in bad_paths:
                with self.subTest(style=label, case=case), tempfile.TemporaryDirectory() as tmp:
                    errors = runner(Path(tmp), lambda leaf: leaf.__setitem__("goldenFile", bad_path))
                    self.assertTrue(any(needle in e for e in errors), f"{label}/{case}: {errors}")

    def test_rejects_golden_file_symlink_escape(self) -> None:
        for label, runner, golden_rel, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as ext:
                root = Path(tmp)
                escaped = Path(ext) / "Escape.json"
                escaped.write_text('{"schemaVersion": 1, "vectors": []}\n', encoding="utf-8")
                link = root / golden_rel
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(escaped)
                errors = runner(root, lambda _leaf: None, write_golden=False)
                self.assertTrue(any("symlink" in e for e in errors), f"{label}: {errors}")

    def test_rejects_unknown_golden_vector_name(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(
                    Path(tmp),
                    lambda leaf: leaf.__setitem__("goldenVectors", ["nonexistent_vector"]),
                )
                self.assertTrue(
                    any("golden vector 'nonexistent_vector' not found in" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_leaf_golden_vector_section_mismatch(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                errors = runner(
                    Path(tmp),
                    lambda leaf: leaf.__setitem__("goldenVectors", ["vec_other"]),
                )
                self.assertTrue(
                    any("vec_other" in e and "no input record with section" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_malformed_golden_files(self) -> None:
        malformed_cases: tuple[tuple[str, bytes, str], ...] = (
            ("bad_utf8", b"\xff\xfe\x00", "could not be loaded"),
            ("bad_schema", b'{"schemaVersion": 2, "vectors": []}', "schemaVersion"),
            (
                "dup_name",
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "vectors": [
                            {"name": "vec_10_1", "input": {"style": "apa7", "records": [{"section": "10.1"}]}},
                            {"name": "vec_10_1", "input": {"style": "apa7", "records": [{"section": "10.1"}]}},
                        ],
                    }
                ).encode("utf-8"),
                "duplicate vector name",
            ),
            (
                "malformed_entry",
                json.dumps({"schemaVersion": 1, "vectors": ["not_an_object"]}).encode("utf-8"),
                "must be a JSON object",
            ),
            (
                "malformed_records",
                json.dumps(
                    {"schemaVersion": 1, "vectors": [{"name": "vec_10_1", "input": {"style": "apa7", "records": [123]}}]}
                ).encode("utf-8"),
                "records",
            ),
        )
        for case, raw_bytes, needle in malformed_cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                gpath = root / "Tests" / "APAGoldenVectors.json"
                gpath.parent.mkdir(parents=True, exist_ok=True)
                gpath.write_bytes(raw_bytes)
                errors = _apa_setup(root, lambda _leaf: None, write_golden=False)
                self.assertTrue(any(needle in e for e in errors), f"{case}: {errors}")

    def test_rejects_implemented_leaf_with_neither_proof_nor_golden(self) -> None:
        for label, runner, _, _, _ in VALIDATORS:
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
            write_golden_file(root, "Tests/APAGoldenVectors.json", [("vec_10_1", ["10.1"])], style="apa7")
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
                root,
                "Tests/HarvardAUGoldenVectors.json",
                [("vec_unsw_journal", ["unsw_journal"])],
                style="harvard_au",
            )
            strict_errors, _ = check_harvard_au_traceability.validate_traceability(
                root, strict_freeze=True
            )
            self.assertTrue(any("unsw_journal" in e for e in strict_errors), strict_errors)


if __name__ == "__main__":
    unittest.main()
