#!/usr/bin/env python3
"""Negative self-tests for Gate 9b (scripts/check_apa7_traceability.py)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
TESTS_DIR = Path(__file__).resolve().parent
for p in (str(SCRIPTS), str(TESTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

from _golden_fixture import write_golden_file  # noqa: E402
import check_apa7_traceability  # noqa: E402


def _base_section_lean(extra_code: str = "", extra_parse: str = "", extra_unsup: str = "") -> str:
    return (
        "namespace CampCite.APA7\nnamespace APASection\n"
        "def isUnsupported : APASection → Bool\n"
        "  | .ch11_6_constitutions => true\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n\n"
        "def code : APASection → String\n"
        '  | .ch10_1_journal => "10.1"\n'
        '  | .ch11_4_case => "11.4"\n'
        '  | .ch11_6_constitutions => "11.6"\n'
        f"{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse : String → Option APASection\n"
        '  | "10.1" => some .ch10_1_journal\n'
        '  | "11.4" => some .ch11_4_case\n'
        '  | "11.6" => some .ch11_6_constitutions\n'
        f"{extra_parse}"
        "  | _ => none\n"
        "end APASection\nend CampCite.APA7\n"
    )


def _entry(
    entry_id: str,
    chapter: str = "Ch10",
    kind: str = "leaf",
    status: str = "implemented",
    ctor: str | None = None,
    module: str | None = None,
    proof_module: str | None = None,
    proof_names: list[str] | None = None,
    golden_file: str | None = None,
    golden_vectors: list[str] | None = None,
    cross_refs: list[str] | None = None,
    ctr_section_h: str | None = None,
    ctr_divergence: str | None = None,
) -> dict[str, object]:
    return {
        "id": entry_id,
        "chapter": chapter,
        "group": chapter,
        "kind": kind,
        "title": "Synthetic APA heading",
        "status": status,
        "constructor": ctor,
        "module": module,
        "proofModule": proof_module,
        "proofNames": proof_names if proof_names is not None else [],
        "goldenFile": golden_file,
        "goldenVectors": golden_vectors if golden_vectors is not None else [],
        "ctrSectionH": ctr_section_h,
        "ctrDivergence": ctr_divergence,
        "crossRefs": cross_refs if cross_refs is not None else [],
        "notes": "",
    }


def _full_valid_entries() -> list[dict[str, object]]:
    return [
        _entry("8.11", chapter="Ch08", kind="rule", status="implemented", ctr_section_h="H0"),
        _entry("9.8", chapter="Ch09", kind="rule", status="implemented", ctr_section_h="H0"),
        _entry(
            "10.1",
            chapter="Ch10",
            kind="leaf",
            status="implemented",
            ctor=".ch10_1_journal",
            module="CampCite/APA7/Ch10_Periodicals.lean",
            proof_module="CampCite/APA7/Proofs/Ch10a_Examples.lean",
            proof_names=["apa_10_1_ok"],
            golden_file="Tests/APAGoldenVectors.json",
            golden_vectors=["vec_10_1"],
            ctr_section_h="H6",
        ),
        _entry(
            "11.4",
            chapter="Ch11",
            kind="leaf",
            status="implemented",
            ctor=".ch11_4_case",
            module="CampCite/APA7/Ch11_Legal.lean",
            proof_module="CampCite/APA7/Proofs/Ch11_Examples.lean",
            proof_names=["apa_11_4_ok"],
            golden_file="Tests/APAGoldenVectors.json",
            golden_vectors=["vec_11_4"],
            ctr_section_h="H13.1",
            cross_refs=["10.1"],
        ),
        _entry(
            "11.6",
            chapter="Ch11",
            kind="leaf",
            status="explicitly_unsupported",
            ctor=".ch11_6_constitutions",
        ),
    ]


def _write_fixture(
    root: Path,
    entries: list[dict[str, object]],
    section_lean: str | None = None,
    divergences: list[object] | None = None,
    write_golden: bool = True,
) -> None:
    (root / "contracts").mkdir(parents=True, exist_ok=True)
    ledger = {
        "schemaVersion": 1,
        "handbook": "APA 7th Edition (2020) + Sept 9, 2025 Generative AI update",
        "chaptersCovered": ["Ch08", "Ch09", "Ch10", "Ch11"],
        "copyrightNotice": "Structural metadata only.",
        "ctrDivergences": divergences if divergences is not None else [f"div_{i}" for i in range(5)],
        "entries": entries,
    }
    (root / "contracts" / "apa7-traceability.json").write_text(json.dumps(ledger, indent=2), encoding="utf-8")
    sec_path = root / "CampCite" / "APA7" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8")
    for rel, content in {
        "CampCite/APA7/Ch10_Periodicals.lean": "-- stub\n",
        "CampCite/APA7/Ch11_Legal.lean": "-- stub\n",
        "CampCite/APA7/Proofs/Ch10a_Examples.lean": "theorem apa_10_1_ok : True := trivial\n",
        "CampCite/APA7/Proofs/Ch11_Examples.lean": "theorem apa_11_4_ok : True := trivial\n",
    }.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if write_golden:
        write_golden_file(
            root,
            "Tests/APAGoldenVectors.json",
            [("vec_10_1", ["10.1"]), ("vec_11_4", ["11.4"])],
            style="apa7",
        )


class TestApa7TraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_strict_freeze(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_apa7_traceability.validate_traceability(root, strict_freeze=True)
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], 3)
            self.assertEqual(stats["implemented_leaves"], 2)
            self.assertEqual(stats["explicitly_unsupported"], 1)

    def test_rejects_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors, _ = check_apa7_traceability.validate_traceability(Path(tmp))
            self.assertTrue(any("missing" in e for e in errors), errors)

    def test_rejects_extra_ctor_and_code_parse_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .ch10_2_book => "10.2"\n',
                extra_parse='  | "10.2" => some .ch10_2_book\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_apa7_traceability.validate_traceability(root)
            self.assertTrue(any("10.2" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "11.4" => some .ch11_4_case\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_apa7_traceability.validate_traceability(root)
            self.assertTrue(any("11.4" in e and "parse" in e for e in errors), errors)

    def test_rejects_unsupported_mismatch_and_missing_proof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace("  | .ch11_6_constitutions => true\n", "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_apa7_traceability.validate_traceability(root)
            self.assertTrue(any("isUnsupported" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["proofNames"] = ["missing_theorem"]
            _write_fixture(root, entries)
            errors, _ = check_apa7_traceability.validate_traceability(root)
            self.assertTrue(any("missing_theorem" in e for e in errors), errors)

    def test_strict_freeze_rejects_planned_and_unproved_leaves(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[3]["status"] = "planned"
            _write_fixture(root, entries)
            non_strict, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=False)
            self.assertEqual(non_strict, [])
            strict, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("planned" in e for e in strict), strict)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["goldenVectors"] = []
            _write_fixture(root, entries)
            non_strict, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=False)
            self.assertTrue(any("10.1" in e for e in non_strict), non_strict)
            strict, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("10.1" in e for e in strict), strict)

    def test_rejects_missing_divergences_and_bad_cross_ref(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["crossRefs"] = ["99.9"]
            _write_fixture(root, entries, divergences=["only_one"])
            errors, _ = check_apa7_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            self.assertIn("ctrDivergences", joined)
            self.assertIn("99.9", joined)

    def test_rejects_unknown_ctr_divergence_id(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["ctrDivergence"] = "nonexistent_override"
            _write_fixture(root, entries)
            errors, _ = check_apa7_traceability.validate_traceability(root)
            self.assertTrue(any("nonexistent_override" in e for e in errors), errors)

    def test_golden_vector_unknown_and_traversal_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["proofModule"] = None
            entries[2]["proofNames"] = []
            entries[2]["goldenFile"] = "Tests/../escape.json"
            entries[2]["goldenVectors"] = ["missing_vec"]
            _write_fixture(root, entries)
            errors, _ = check_apa7_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("traversal" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_apa7_traceability.py"), "--strict-freeze"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("PASS", proc.stdout)
        self.assertIn("0 planned", proc.stdout)


if __name__ == "__main__":
    unittest.main()
