#!/usr/bin/env python3
"""Negative mutation-killing tests for golden-vector bindings in Gates 9, 9b, 9c, and 9d."""

from __future__ import annotations

import importlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import ModuleType
from typing import Callable

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
TESTS_DIR = Path(__file__).resolve().parent
for p in (str(SCRIPTS), str(TESTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

from _golden_fixture import write_golden_file  # noqa: E402
import check_apa7_traceability  # noqa: E402
import check_harvard_au_traceability  # noqa: E402
import check_ieee_traceability  # noqa: E402
import check_traceability  # noqa: E402
import run_gates  # noqa: E402
import style_registry  # noqa: E402
import traceability_common  # noqa: E402
import traceability_golden  # noqa: E402
import test_apa7_traceability as t_apa  # noqa: E402
import test_harvard_au_traceability as t_au  # noqa: E402
import test_ieee_traceability as t_ieee  # noqa: E402
import test_traceability as t_ctr  # noqa: E402


def _make_setup(
    test_mod: ModuleType,
    checker_mod: ModuleType,
    leaf_idx: int,
    golden_rel: str,
    leaf_vec: str,
    default_vectors: list[tuple[str, list[str]]],
    default_style: str | None,
) -> Callable[..., list[str]]:
    def _runner(
        root: Path,
        mutate: Callable[[dict[str, object]], None],
        write_golden: bool = True,
        golden_style: str | None = default_style,
    ) -> list[str]:
        entries = test_mod._full_valid_entries()
        leaf = entries[leaf_idx]
        leaf["proofModule"] = None
        leaf["proofNames"] = []
        leaf["goldenFile"] = golden_rel
        leaf["goldenVectors"] = [leaf_vec]
        mutate(leaf)
        test_mod._write_fixture(root, entries, write_golden=False)
        if write_golden:
            write_golden_file(root, golden_rel, default_vectors, style=golden_style)
        errors, _ = checker_mod.validate_traceability(root, strict_freeze=False)
        return errors

    return _runner


_ctr_setup = _make_setup(
    t_ctr,
    check_traceability,
    2,
    "Tests/CTR13LeafVectors.json",
    "vec_g1_1",
    [("vec_g1_1", ["G1.1"]), ("vec_g2_1", ["G2.1"]), ("vec_other", ["G2.1"])],
    None,
)
_apa_setup = _make_setup(
    t_apa,
    check_apa7_traceability,
    2,
    "Tests/APAGoldenVectors.json",
    "vec_10_1",
    [("vec_10_1", ["10.1"]), ("vec_11_4", ["11.4"]), ("vec_other", ["11.4"])],
    "apa7",
)
_au_setup = _make_setup(
    t_au,
    check_harvard_au_traceability,
    1,
    "Tests/HarvardAUGoldenVectors.json",
    "vec_unsw_journal",
    [
        ("vec_unsw_journal", ["unsw_journal"]),
        ("vec_agps6_dataset", ["agps6_dataset"]),
        ("vec_apa_preprint", ["apa_preprint"]),
        ("vec_aglc_case", ["aglc_case"]),
        ("vec_other", ["aglc_case"]),
    ],
    "harvard_au",
)
_ieee_setup = _make_setup(
    t_ieee,
    check_ieee_traceability,
    1,
    "Tests/IEEEGoldenVectors.json",
    "vec_ii_a",
    [(f"vec_ii_{ch.lower()}", [f"II.{ch}"]) for ch in "ABCDEFGHIJKLMNOPQRST"] + [("vec_other", ["II.M"])],
    "ieee",
)

VALIDATORS = (
    ("ctr13", _ctr_setup, "Tests/CTR13LeafVectors.json", "G1.1", "vec_g1_1"),
    ("apa7", _apa_setup, "Tests/APAGoldenVectors.json", "10.1", "vec_10_1"),
    ("harvard_au", _au_setup, "Tests/HarvardAUGoldenVectors.json", "unsw_journal", "vec_unsw_journal"),
    ("ieee", _ieee_setup, "Tests/IEEEGoldenVectors.json", "II.A", "vec_ii_a"),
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
        self.assertEqual(executed, {p.as_posix() for p in style_registry.GOLDEN_VECTOR_FILES})
        for spec in style_registry.STYLE_SPECS:
            mod = importlib.import_module(Path(spec.traceability_script).stem)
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
            ("ctr13", _ctr_setup, "ieee"),
            ("apa7", _apa_setup, "harvard_au"),
            ("apa7", _apa_setup, None),
            ("harvard_au", _au_setup, "apa7"),
            ("harvard_au", _au_setup, None),
            ("ieee", _ieee_setup, "apa7"),
            ("ieee", _ieee_setup, None),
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

    def test_rejects_implemented_leaf_with_only_proof_and_no_golden(self) -> None:
        proof_specs = (
            ("ctr13", _ctr_setup, "CampCite/CTR13/Proofs/G01_Examples.lean", ["g1_1_ok"]),
            ("apa7", _apa_setup, "CampCite/APA7/Proofs/Ch10a_Examples.lean", ["apa_10_1_ok"]),
            ("harvard_au", _au_setup, "CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean", ["unsw_journal_ok"]),
            ("ieee", _ieee_setup, "CampCite/IEEE/Proofs/Numbering.lean", ["ieee_numbering_ok"]),
        )
        for label, runner, pmod, pnames in proof_specs:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                def _proof_only(leaf: dict[str, object], pm: str = pmod, pn: list[str] = pnames) -> None:
                    leaf["proofModule"] = pm
                    leaf["proofNames"] = pn
                    leaf["goldenFile"] = None
                    leaf["goldenVectors"] = []

                errors = runner(Path(tmp), _proof_only)
                self.assertTrue(
                    any("goldenFile" in e and "goldenVectors" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rule_entry_allows_lean_proof_without_golden_vectors(self) -> None:
        rule_specs = (
            ("ctr13", t_ctr, check_traceability, "CampCite/CTR13/Proofs/G01_Examples.lean", ["g1_1_ok"]),
            ("apa7", t_apa, check_apa7_traceability, "CampCite/APA7/Proofs/Ch10a_Examples.lean", ["apa_10_1_ok"]),
            ("harvard_au", t_au, check_harvard_au_traceability, "CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean", ["unsw_journal_ok"]),
            ("ieee", t_ieee, check_ieee_traceability, "CampCite/IEEE/Proofs/Numbering.lean", ["ieee_numbering_ok"]),
        )
        for label, mod, validator, pmod, pnames in rule_specs:
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = mod._full_valid_entries()
                entries[0]["proofModule"] = pmod
                entries[0]["proofNames"] = pnames
                entries[0]["goldenFile"] = None
                entries[0]["goldenVectors"] = []
                mod._write_fixture(root, entries)
                errors, _ = validator.validate_traceability(root, strict_freeze=False)
                self.assertEqual(errors, [], f"{label}: {errors}")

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
                    any("goldenFile" in e and "goldenVectors" in e for e in errors),
                    f"{label}: {errors}",
                )

        strict_cases = (
            (t_apa, check_apa7_traceability, 2, "Tests/APAGoldenVectors.json", "vec_10_1", "10.1", "apa7"),
            (t_au, check_harvard_au_traceability, 1, "Tests/HarvardAUGoldenVectors.json", "vec_unsw_journal", "unsw_journal", "harvard_au"),
            (t_ieee, check_ieee_traceability, 1, "Tests/IEEEGoldenVectors.json", "vec_ii_a", "II.A", "ieee"),
        )
        for mod, validator, idx, gfile, vname, sec, style in strict_cases:
            with self.subTest(style=style, mode="strict"), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = mod._full_valid_entries()
                entries[idx]["proofModule"] = None
                entries[idx]["proofNames"] = []
                entries[idx]["goldenFile"] = gfile
                entries[idx]["goldenVectors"] = []
                mod._write_fixture(root, entries, write_golden=False)
                write_golden_file(root, gfile, [(vname, [sec])], style=style)
                strict_errors, _ = validator.validate_traceability(root, strict_freeze=True)
                self.assertTrue(any(sec in e for e in strict_errors), strict_errors)

    def test_expected_style_frozenset_accepts_member_styles_and_rejects_others(self) -> None:
        allowed = frozenset({"chicago_nb", "chicago_ad"})
        for style, should_pass in (("chicago_nb", True), ("chicago_ad", True), ("apa7", False), (None, False)):
            with self.subTest(style=style), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                rel = "Tests/Chicago18GoldenVectors.json"
                write_golden_file(root, rel, [("vec_ch14", ["14.1"])], style=style)
                entry = {"id": "14.1", "kind": "leaf", "goldenFile": rel, "goldenVectors": ["vec_ch14"]}
                errs: list[str] = []
                traceability_golden.check_entry_golden_vectors(
                    root,
                    entry,
                    {},
                    errs,
                    traceability_common.check_contained_rel_path,
                    allowed_golden_files=(rel,),
                    expected_style=allowed,
                )
                if should_pass:
                    self.assertEqual(errs, [], errs)
                else:
                    self.assertTrue(any("has style" in e and "expected" in e for e in errs), errs)


if __name__ == "__main__":
    unittest.main()
