#!/usr/bin/env python3
"""Negative self-tests for Gate 9 (scripts/check_traceability.py)."""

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
import check_traceability  # noqa: E402


def _base_section_lean(extra_code: str = "", extra_parse: str = "", extra_unsup: str = "") -> str:
    planned_code = "\n".join(f'  | .g{i:02d} .g{i}_1 => "G{i}.1"' for i in range(3, 34))
    planned_parse = "\n".join(f'  | "G{i}.1" => some (.g{i:02d} .g{i}_1)' for i in range(3, 34))
    return (
        "namespace CampCite.CTR13\nnamespace CTRSection\n"
        "def isUnsupported : CTRSection → Bool\n"
        "  | .g15 .g15_1 => true\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n\n"
        "def code : CTRSection → String\n"
        '  | .g01 .g1_1 => "G1.1"\n'
        '  | .g02 .g2_1 => "G2.1"\n'
        f"{planned_code}\n"
        f"{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse (s : String) : Option CTRSection :=\n"
        "  match s with\n"
        '  | "G1.1" => some (.g01 .g1_1)\n'
        '  | "G2.1" => some (.g02 .g2_1)\n'
        f"{planned_parse}\n"
        f"{extra_parse}"
        "  | _ => none\n"
        "end CTRSection\nend CampCite.CTR13\n"
    )


def _entry(
    entry_id: str, section: str = "G", group: str = "G01", kind: str = "leaf",
    status: str = "planned", ctor: str | None = None, module: str | None = None,
    proof_module: str | None = None, proof_names: list[str] | None = None,
    golden_file: str | None = None, golden_vectors: list[str] | None = None,
    cross_refs: list[str] | None = None,
) -> dict[str, object]:
    return {
        "id": entry_id, "section": section, "group": group, "kind": kind,
        "title": "Synthetic heading", "pdfPages": [69], "handbookPages": [42],
        "status": status, "constructor": ctor, "module": module,
        "proofModule": proof_module, "proofNames": proof_names if proof_names is not None else [],
        "goldenFile": golden_file, "goldenVectors": golden_vectors if golden_vectors is not None else [],
        "citationOrderSlots": [], "variants": [], "titleCasing": "sentence",
        "placeRule": "omit", "doiUrlRule": "none", "includeInBibliography": True,
        "inTextRule": "author_year", "crossRefs": cross_refs if cross_refs is not None else [], "notes": "",
    }


def _write_fixture(
    root: Path, entries: list[dict[str, object]], section_lean: str | None = None,
    sections_covered: object = None, write_golden: bool = True,
) -> None:
    (root / "contracts").mkdir(parents=True, exist_ok=True)
    ledger = {
        "schemaVersion": 1, "handbook": "Cite Them Right (13th ed., 2025)",
        "sectionsCovered": ["E", "F", "G1-G33"] if sections_covered is None else sections_covered,
        "pdfPageRange": [52, 148], "handbookPageRange": [25, 121],
        "copyrightNotice": "Structural metadata only.",
        "stage2Notes": {"remainingWireProof": "COMPLETE", "sectionFindings": []},
        "entries": entries,
    }
    (root / "contracts" / "ctr13-traceability.json").write_text(json.dumps(ledger, indent=2), encoding="utf-8")
    sec_path = root / "CampCite" / "CTR13" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8")
    for rel, content in {
        "CampCite/CTR13/Sections/G01_Books.lean": "-- stub\n",
        "CampCite/CTR13/Sections/G02_Periodicals.lean": "-- stub\n",
        "CampCite/CTR13/Proofs/G01_Examples.lean": "theorem g1_1_ok : True := trivial\n",
        "CampCite/CTR13/Proofs/G02_Examples.lean": "example g2_1_ok : True := trivial\n",
    }.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if write_golden:
        write_golden_file(
            root, "Tests/CTR13LeafVectors.json", [("vec_g1_1", ["G1.1"]), ("vec_g2_1", ["G2.1"])]
        )


def _full_valid_entries() -> list[dict[str, object]]:
    entries = [
        _entry("E.rule", section="E", group="E", kind="rule", status="implemented"),
        _entry("F.rule", section="F", group="F", kind="rule", status="contextual"),
        _entry("G1.1", group="G01", status="implemented", ctor=".g01 .g1_1",
               module="CampCite/CTR13/Sections/G01_Books.lean",
               proof_module="CampCite/CTR13/Proofs/G01_Examples.lean", proof_names=["g1_1_ok"],
               golden_file="Tests/CTR13LeafVectors.json", golden_vectors=["vec_g1_1"]),
        _entry("G2.1", group="G02", status="implemented", ctor=".g02 .g2_1",
               module="CampCite/CTR13/Sections/G02_Periodicals.lean",
               proof_module="CampCite/CTR13/Proofs/G02_Examples.lean", proof_names=["g2_1_ok"],
               golden_file="Tests/CTR13LeafVectors.json", golden_vectors=["vec_g2_1"],
               cross_refs=["G1.1"]),
    ]
    for idx in range(3, 34):
        st = "explicitly_unsupported" if idx == 15 else "planned"
        entries.append(_entry(f"G{idx}.1", group=f"G{idx:02d}", kind="leaf", status=st, ctor=f".g{idx:02d} .g{idx}_1"))
    return entries


class TestTraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_non_strict(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_traceability.validate_traceability(root)
            self.assertEqual(errors, [])
            self.assertEqual(stats["total"], 35)
            self.assertEqual(stats["frozen_ctors"], 33)

    def test_rejects_missing_group_g33(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = [e for e in _full_valid_entries() if e["group"] != "G33"]
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G33" in e for e in errors), errors)

    def test_rejects_duplicate_id(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries.append(_entry("G3.1", group="G03", status="planned", ctor=".g03 .g3_dup"))
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("duplicate id" in e.lower() and "G3.1" in e for e in errors), errors)

    def test_rejects_invalid_enum_and_status(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[-1]["status"] = "done_ish"
            entries[-1]["kind"] = "bogus_kind"
            entries[-1]["titleCasing"] = "all_caps"
            entries[-1]["placeRule"] = "always_include"
            entries[-1]["doiUrlRule"] = "maybe"
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            for bad in ("done_ish", "bogus_kind", "all_caps", "always_include", "maybe"):
                self.assertIn(bad, joined)

    def test_rejects_extra_constructor_in_section_lean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .g02 .g2_2 => "G2.2"\n',
                extra_parse='  | "G2.2" => some (.g02 .g2_2)\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G2.2" in e and "CTRSection" in e for e in errors), errors)

    def test_rejects_code_parse_mismatch_in_section_lean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "G2.1" => some (.g02 .g2_1)\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G2.1" in e and "parse" in e for e in errors), errors)

    def test_rejects_unsupported_missing_from_isUnsupported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace("  | .g15 .g15_1 => true\n", "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G15.1" in e and "isUnsupported" in e for e in errors), errors)

    def test_rejects_extra_isUnsupported_not_in_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(extra_unsup="  | .g03 .g3_1 => true\n")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any(".g03 .g3_1" in e and "isUnsupported" in e for e in errors), errors)

    def test_rejects_missing_proof_theorem_name(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["proofNames"] = ["g1_1_nonexistent"]
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("g1_1_nonexistent" in e for e in errors), errors)

    def test_rejects_bad_cross_ref_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["crossRefs"] = ["G99.9"]
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G99.9" in e for e in errors), errors)

    def test_rejects_bad_pdf_pages_empty_title_and_dup_ctor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[-1]["pdfPages"] = [90, 89]
            entries[-1]["title"] = "   "
            entries[3]["constructor"] = ".g01 .g1_1"
            _write_fixture(root, entries)
            errors, _ = check_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            self.assertIn("pdfPages", joined)
            self.assertIn("title", joined)
            self.assertIn("duplicate constructor", joined.lower())

    def test_strict_freeze_rejects_planned_candidate_and_empty_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[-1]["status"] = "candidate_unsupported"
            _write_fixture(root, entries)
            non_strict_errors, _ = check_traceability.validate_traceability(root, strict_freeze=False)
            self.assertEqual(non_strict_errors, [])
            strict_errors, _ = check_traceability.validate_traceability(root, strict_freeze=True)
            joined = "\n".join(strict_errors)
            self.assertIn("planned", joined)
            self.assertIn("candidate_unsupported", joined)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["goldenVectors"] = []
            _write_fixture(root, entries)
            non_strict_errors, _ = check_traceability.validate_traceability(root, strict_freeze=False)
            self.assertTrue(any("G1.1" in e for e in non_strict_errors), non_strict_errors)
            strict_errors, _ = check_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("G1.1" in e for e in strict_errors), strict_errors)

    def test_rejects_code_parse_constructor_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace(
                '| "G2.1" => some (.g02 .g2_1)', '| "G2.1" => some (.g01 .g1_1)'
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_traceability.validate_traceability(root)
            self.assertTrue(any("G2.1" in e and "mismatch" in e for e in errors), errors)

    def test_rejects_non_list_fields_without_type_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["crossRefs"] = 123
            entries[2]["proofNames"] = 456
            entries[2]["pdfPages"] = "69"
            _write_fixture(root, entries, sections_covered=789)
            errors, _ = check_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            for field in ("sectionsCovered", "crossRefs", "proofNames", "pdfPages"):
                self.assertIn(field, joined)

    def test_rejects_unrecognized_or_commented_section_arms(self) -> None:
        cases = (
            ('| .g02 .g2_1 => "G2.1"', '| .g02 .g2_1 => "G2.1" -- trailing'),
            ('| "G2.1" => some (.g02 .g2_1)', '| "G2.1" => some (.g02 .g2_1) -- trailing'),
            ('| .g02 .g2_1 => "G2.1"', '| .g02 .g2_1 => helper'),
        )
        for old, new in cases:
            with self.subTest(arm=new):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    lean = _base_section_lean().replace(old, new)
                    _write_fixture(root, _full_valid_entries(), section_lean=lean)
                    errors, _ = check_traceability.validate_traceability(root)
                    self.assertTrue(any("unrecognized arm" in e.lower() for e in errors), errors)

    def test_golden_vector_strict_freeze_and_mismatch_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["proofModule"] = None
            entries[2]["proofNames"] = []
            entries[2]["goldenFile"] = "Tests/CTR13LeafVectors.json"
            entries[2]["goldenVectors"] = ["wrong_vec"]
            _write_fixture(root, entries)
            vec_path = root / "Tests" / "CTR13LeafVectors.json"
            vec_path.parent.mkdir(parents=True, exist_ok=True)
            vec_path.write_text(
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "vectors": [
                            {"name": "wrong_vec", "input": {"records": [{"section": "G2.1"}]}}
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errors, _ = check_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("wrong_vec" in e and "section" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_traceability.py"), "--strict-freeze"],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("PASS", proc.stdout)
        self.assertIn("0 planned", proc.stdout)
        self.assertIn("0 candidate_unsupported", proc.stdout)


if __name__ == "__main__":
    unittest.main()
