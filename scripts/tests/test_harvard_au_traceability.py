#!/usr/bin/env python3
"""Negative self-tests for Gate 9c (scripts/check_harvard_au_traceability.py)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_harvard_au_traceability  # noqa: E402


def _base_section_lean(
    extra_code: str = "",
    extra_parse: str = "",
    extra_basis: str = "",
    extra_unsup: str = "",
) -> str:
    return (
        "namespace CampCite.HarvardAU\n"
        "inductive HarvardAUBasis where\n"
        "  | unswOfficial | agps6 | apaAdaptation | aglcAdaptation | unsupported\n"
        "namespace HarvardAUSection\n"
        "def code : HarvardAUSection → String\n"
        '  | .unsw_journal => "unsw_journal"\n'
        '  | .agps6_dataset => "agps6_dataset"\n'
        '  | .apa_preprint => "apa_preprint"\n'
        '  | .aglc_case => "aglc_case"\n'
        f"{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse : String → Option HarvardAUSection\n"
        '  | "unsw_journal" => some .unsw_journal\n'
        '  | "agps6_dataset" => some .agps6_dataset\n'
        '  | "apa_preprint" => some .apa_preprint\n'
        '  | "aglc_case" => some .aglc_case\n'
        f"{extra_parse}"
        "  | _ => none\n\n"
        "def basis : HarvardAUSection → HarvardAUBasis\n"
        "  | .unsw_journal => .unswOfficial\n"
        "  | .agps6_dataset => .agps6\n"
        "  | .apa_preprint => .apaAdaptation\n"
        "  | .aglc_case => .aglcAdaptation\n"
        f"{extra_basis}"
        "  | .explicitlyUnsupported _ => .unsupported\n\n"
        "def isUnsupported : HarvardAUSection → Bool\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n"
        "end HarvardAUSection\nend CampCite.HarvardAU\n"
    )


def _entry(
    entry_id: str,
    basis: str = "unsw_official",
    kind: str = "leaf",
    status: str = "implemented",
    ctor: str | None = None,
    module: str | None = None,
    proof_module: str | None = None,
    proof_names: list[str] | None = None,
    source_type: str | None = None,
    cross_refs: list[str] | None = None,
) -> dict[str, object]:
    return {
        "id": entry_id,
        "basis": basis,
        "kind": kind,
        "title": "Synthetic Harvard AU heading",
        "status": status,
        "constructor": ctor,
        "module": module,
        "proofModule": proof_module,
        "proofNames": proof_names if proof_names is not None else [],
        "sourceType": source_type,
        "crossRefs": cross_refs if cross_refs is not None else [],
        "notes": "",
    }


def _full_valid_entries() -> list[dict[str, object]]:
    return [
        _entry("unsw_rule_in_text", basis="unsw_official", kind="rule", status="implemented"),
        _entry(
            "unsw_journal",
            basis="unsw_official",
            kind="leaf",
            status="implemented",
            ctor=".unsw_journal",
            module="CampCite/HarvardAU/UNSW_Journals.lean",
            proof_module="CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean",
            proof_names=["unsw_journal_ok"],
            source_type="journal_article",
        ),
        _entry(
            "agps6_dataset",
            basis="agps6",
            kind="leaf",
            status="implemented",
            ctor=".agps6_dataset",
            module="CampCite/HarvardAU/Fallback_AGPS6_Datasets.lean",
            proof_module="CampCite/HarvardAU/Proofs/Fallback_Examples.lean",
            proof_names=["agps6_dataset_ok"],
            source_type="dataset",
        ),
        _entry(
            "apa_preprint",
            basis="apa_adaptation",
            kind="leaf",
            status="implemented",
            ctor=".apa_preprint",
            module="CampCite/HarvardAU/Fallback_APA_Ch10_Preprints.lean",
            proof_module="CampCite/HarvardAU/Proofs/Fallback_Examples.lean",
            proof_names=["apa_preprint_ok"],
            source_type="preprint",
        ),
        _entry(
            "aglc_case",
            basis="aglc_adaptation",
            kind="leaf",
            status="implemented",
            ctor=".aglc_case",
            module="CampCite/HarvardAU/Fallback_AGLC_Ch02_Cases.lean",
            proof_module="CampCite/HarvardAU/Proofs/Fallback_Examples.lean",
            proof_names=["aglc_case_ok"],
            source_type="case_law",
            cross_refs=["unsw_journal"],
        ),
    ]


def _write_fixture(
    root: Path,
    entries: list[dict[str, object]],
    section_lean: str | None = None,
    bases_covered: list[str] | None = None,
) -> None:
    (root / "contracts").mkdir(parents=True, exist_ok=True)
    ledger = {
        "schemaVersion": 1,
        "handbook": "UNSW Sydney Harvard Referencing Guide + AGPS 6th / APA / AGLC4 adaptations",
        "basesCovered": (
            bases_covered
            if bases_covered is not None
            else ["unsw_official", "agps6", "apa_adaptation", "aglc_adaptation"]
        ),
        "copyrightNotice": "Structural metadata only.",
        "entries": entries,
    }
    (root / "contracts" / "harvard-au-traceability.json").write_text(
        json.dumps(ledger, indent=2), encoding="utf-8"
    )
    sec_path = root / "CampCite" / "HarvardAU" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(
        section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8"
    )
    for rel, content in {
        "CampCite/HarvardAU/UNSW_Journals.lean": "-- stub\n",
        "CampCite/HarvardAU/Fallback_AGPS6_Datasets.lean": "-- stub\n",
        "CampCite/HarvardAU/Fallback_APA_Ch10_Preprints.lean": "-- stub\n",
        "CampCite/HarvardAU/Fallback_AGLC_Ch02_Cases.lean": "-- stub\n",
        "CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean": "theorem unsw_journal_ok : True := trivial\n",
        "CampCite/HarvardAU/Proofs/Fallback_Examples.lean": (
            "theorem agps6_dataset_ok : True := trivial\n"
            "theorem apa_preprint_ok : True := trivial\n"
            "theorem aglc_case_ok : True := trivial\n"
        ),
    }.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


class TestHarvardAuTraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_strict_freeze(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_harvard_au_traceability.validate_traceability(
                root, strict_freeze=True
            )
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], 4)
            self.assertEqual(stats["implemented_leaves"], 4)
            self.assertEqual(stats["planned"], 0)

    def test_rejects_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors, _ = check_harvard_au_traceability.validate_traceability(Path(tmp))
            self.assertTrue(any("missing" in e for e in errors), errors)

    def test_rejects_missing_and_extra_constructor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .unsw_book => "unsw_book"\n',
                extra_parse='  | "unsw_book" => some .unsw_book\n',
                extra_basis="  | .unsw_book => .unswOfficial\n",
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("unsw_book" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "aglc_case" => some .aglc_case\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("aglc_case" in e and "parse" in e for e in errors), errors)

    def test_rejects_invalid_basis_and_basis_parity_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["basis"] = "bogus_basis"
            _write_fixture(root, entries)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("basis" in e and "bogus_basis" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["basis"] = "unsw_official"
            _write_fixture(root, entries)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(
                any("agps6_dataset" in e and "basis" in e for e in errors), errors
            )

    def test_rejects_missing_proof_and_bad_cross_ref(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["proofNames"] = ["missing_theorem_name"]
            entries[4]["crossRefs"] = ["nonexistent_id"]
            _write_fixture(root, entries)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            self.assertIn("missing_theorem_name", joined)
            self.assertIn("nonexistent_id", joined)

    def test_strict_freeze_rejects_planned_and_unproved_leaves(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["proofNames"] = []
            entries[4]["status"] = "planned"
            _write_fixture(root, entries)
            non_strict, _ = check_harvard_au_traceability.validate_traceability(
                root, strict_freeze=False
            )
            self.assertEqual(non_strict, [])
            strict, _ = check_harvard_au_traceability.validate_traceability(
                root, strict_freeze=True
            )
            joined = "\n".join(strict)
            self.assertIn("planned", joined)
            self.assertIn("unsw_journal", joined)

    def test_rejects_missing_bases_covered(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries(), bases_covered=["unsw_official"])
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("basesCovered" in e for e in errors), errors)

    def test_rejects_proof_module_outside_proofs_dir_and_missing_basis_ctor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["proofModule"] = "CampCite/HarvardAU/UNSW_Journals.lean"
            _write_fixture(root, entries)
            (root / "CampCite" / "HarvardAU" / "UNSW_Journals.lean").write_text(
                "theorem unsw_journal_ok : True := trivial\n", encoding="utf-8"
            )
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("CampCite/HarvardAU/Proofs/" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace("  | .aglc_case => .aglcAdaptation\n", "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(
                any("aglc_case" in e and "basis" in e for e in errors), errors
            )

    def test_rejects_traversal_absolute_symlink_and_outside_module(self) -> None:
        cases = [
            ("traversal_proof", "implemented", "proofModule", "CampCite/HarvardAU/Proofs/../../Other.lean", ["ok"], "traversal"),
            ("abs_proof", "implemented", "proofModule", "/etc/passwd", ["ok"], "absolute"),
            ("nul_proof", "implemented", "proofModule", "CampCite/HarvardAU/Proofs/a\x00.lean", ["ok"], "invalid"),
            ("backslash_proof", "implemented", "proofModule", r"CampCite\HarvardAU\Proofs\a.lean", ["ok"], "invalid"),
            ("drive_rel_proof", "implemented", "proofModule", "C:foo.lean", ["ok"], "absolute"),
            ("empty_names_bad_proof", "implemented", "proofModule", "CampCite/APA7/Proofs/SortOrder.lean", [], "CampCite/HarvardAU/Proofs/"),
            ("outside_module", "implemented", "module", "CampCite/APA7/Ch08_InText.lean", ["ok"], "CampCite/HarvardAU/"),
            ("sibling_prefix_module", "implemented", "module", "CampCite/HarvardAU2/Foo.lean", ["ok"], "CampCite/HarvardAU/"),
            ("planned_bad_module", "planned", "module", "CampCite/APA7/Ch08_InText.lean", [], "CampCite/HarvardAU/"),
            ("traversal_module", "implemented", "module", "CampCite/HarvardAU/../APA7/Plan.lean", ["ok"], "traversal"),
        ]
        for label, status, field, bad_path, pnames, needle in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[1]["status"] = status
                entries[1][field] = bad_path
                entries[1]["proofNames"] = pnames
                _write_fixture(root, entries)
                errors, _ = check_harvard_au_traceability.validate_traceability(root)
                self.assertTrue(any(needle in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            target = Path(outside) / "Escape.lean"
            target.write_text("theorem unsw_journal_ok : True := trivial\n", encoding="utf-8")
            _write_fixture(root, _full_valid_entries())
            link = root / "CampCite" / "HarvardAU" / "Proofs" / "UNSW_ExamplesA.lean"
            link.unlink()
            link.symlink_to(target)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            ext_dir = Path(outside) / "Proofs"
            ext_dir.mkdir()
            (ext_dir / "UNSW_ExamplesA.lean").write_text(
                "theorem unsw_journal_ok : True := trivial\n", encoding="utf-8"
            )
            _write_fixture(root, _full_valid_entries())
            proofs_dir = root / "CampCite" / "HarvardAU" / "Proofs"
            for child in list(proofs_dir.iterdir()):
                child.unlink()
            proofs_dir.rmdir()
            proofs_dir.symlink_to(ext_dir)
            errors, _ = check_harvard_au_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

    def test_golden_vector_missing_file_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["proofModule"] = None
            entries[1]["proofNames"] = []
            entries[1]["goldenFile"] = "Tests/HarvardAUGoldenVectors.json"
            entries[1]["goldenVectors"] = ["vec_1"]
            _write_fixture(root, entries)
            errors, _ = check_harvard_au_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("does not exist" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_harvard_au_traceability.py"), "--strict-freeze"],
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
