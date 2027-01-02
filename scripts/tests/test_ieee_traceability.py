#!/usr/bin/env python3
"""Negative self-tests for Gate 9d (scripts/check_ieee_traceability.py)."""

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
import check_ieee_traceability  # noqa: E402

TOC_LETTERS = tuple("ABCDEFGHIJKLMNOPQRST")


def _base_section_lean(
    extra_code: str = "",
    extra_parse: str = "",
    extra_basis: str = "",
    extra_unsup: str = "",
    omit_letters: set[str] | None = None,
) -> str:
    omit = omit_letters or set()
    letters = [ch for ch in TOC_LETTERS if ch not in omit]
    code_arms = "".join(f'  | .secII_{ch}_leaf => "II.{ch}"\n' for ch in letters)
    parse_arms = "".join(f'  | "II.{ch}" => some .secII_{ch}_leaf\n' for ch in letters)
    return (
        "namespace CampCite.IEEE\n"
        "inductive IEEEBasis where\n"
        "  | ieeeOfficial | unsupported\n"
        "namespace IEEESection\n"
        "def code : IEEESection → String\n"
        f"{code_arms}{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse : String → Option IEEESection\n"
        f"{parse_arms}{extra_parse}"
        "  | _ => none\n\n"
        "def basis : IEEESection → IEEEBasis\n"
        f"{extra_basis}"
        "  | .explicitlyUnsupported _ => .unsupported\n"
        "  | _ => .ieeeOfficial\n\n"
        "def isUnsupported : IEEESection → Bool\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n"
        "end IEEESection\nend CampCite.IEEE\n"
    )


def _entry(
    entry_id: str,
    basis: str = "ieee_official",
    kind: str = "leaf",
    status: str = "implemented",
    ctor: str | None = None,
    module: str | None = None,
    proof_module: str | None = None,
    proof_names: list[str] | None = None,
    golden_file: str | None = None,
    golden_vectors: list[str] | None = None,
    source_type: str | None = None,
    cross_refs: list[str] | None = None,
) -> dict[str, object]:
    return {
        "id": entry_id,
        "basis": basis,
        "kind": kind,
        "title": "Synthetic IEEE heading",
        "status": status,
        "constructor": ctor,
        "module": module,
        "proofModule": proof_module,
        "proofNames": proof_names if proof_names is not None else [],
        "goldenFile": golden_file,
        "goldenVectors": golden_vectors if golden_vectors is not None else [],
        "sourceType": source_type,
        "crossRefs": cross_refs if cross_refs is not None else [],
        "notes": "",
    }


def _full_valid_entries(omit_letters: set[str] | None = None) -> list[dict[str, object]]:
    omit = omit_letters or set()
    entries = [
        _entry(
            "I.A",
            basis="ieee_official",
            kind="rule",
            status="implemented",
            module="CampCite/IEEE/SecI_Numbering.lean",
            proof_module="CampCite/IEEE/Proofs/Numbering.lean",
            proof_names=["ieee_numbering_ok"],
        )
    ]
    for ch in TOC_LETTERS:
        if ch in omit:
            continue
        eid = f"II.{ch}"
        entries.append(
            _entry(
                eid,
                basis="ieee_official",
                kind="leaf",
                status="implemented",
                ctor=f".secII_{ch}_leaf",
                module=f"CampCite/IEEE/Sections/II_{ch}_Leaf.lean",
                golden_file="Tests/IEEEGoldenVectors.json",
                golden_vectors=[f"vec_ii_{ch.lower()}"],
                source_type="book",
                cross_refs=["II.B"] if ch == "M" and "B" not in omit else [],
            )
        )
    return entries


def _write_fixture(
    root: Path,
    entries: list[object],
    section_lean: str | None = None,
    bases_covered: list[str] | None = None,
    write_golden: bool = True,
) -> None:
    (root / "contracts").mkdir(parents=True, exist_ok=True)
    ledger = {
        "schemaVersion": 1,
        "handbook": "IEEE Reference Guide (V 3.28.2025)",
        "basesCovered": bases_covered if bases_covered is not None else ["ieee_official"],
        "copyrightNotice": "Structural metadata only.",
        "entries": entries,
    }
    (root / "contracts" / "ieee-traceability.json").write_text(
        json.dumps(ledger, indent=2), encoding="utf-8"
    )
    sec_path = root / "CampCite" / "IEEE" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(
        section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8"
    )
    stubs = {
        "CampCite/IEEE/SecI_Numbering.lean": "-- stub\n",
        "CampCite/IEEE/Proofs/Numbering.lean": "theorem ieee_numbering_ok (n : Nat) : n = n := rfl\n",
    }
    for ch in TOC_LETTERS:
        stubs[f"CampCite/IEEE/Sections/II_{ch}_Leaf.lean"] = "-- stub\n"
    for rel, content in stubs.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if write_golden:
        write_golden_file(
            root,
            "Tests/IEEEGoldenVectors.json",
            [(f"vec_ii_{ch.lower()}", [f"II.{ch}"]) for ch in TOC_LETTERS],
            style="ieee",
        )


class TestIEEETraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_strict_freeze(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_ieee_traceability.validate_traceability(root, strict_freeze=True)
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], 20)
            self.assertEqual(stats["implemented_leaves"], 20)
            self.assertEqual(stats["planned"], 0)

    def test_rejects_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors, _ = check_ieee_traceability.validate_traceability(Path(tmp))
            self.assertTrue(any("missing" in e for e in errors), errors)

    def test_rejects_missing_leaf_and_unparsed_constructor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .secII_B_chapter => "II.B_chapter"\n',
                extra_parse='  | "II.B_chapter" => some .secII_B_chapter\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("II.B_chapter" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "II.M" => some .secII_M_leaf\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("II.M" in e and "parse" in e for e in errors), errors)

    def test_rejects_deleted_toc_letter_even_when_section_and_ledger_agree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries(omit_letters={"F"})
            lean = _base_section_lean(omit_letters={"F"})
            _write_fixture(root, entries, section_lean=lean)
            errors, _ = check_ieee_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("II.F" in e and "TOC" in e for e in errors), errors)

    def test_rejects_implemented_rule_missing_proof_bindings(self) -> None:
        cases = (
            ("missing_both", None, []),
            ("missing_module", None, ["ieee_numbering_ok"]),
            ("empty_names", "CampCite/IEEE/Proofs/Numbering.lean", []),
        )
        for label, pmod, pnames in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[0]["proofModule"] = pmod
                entries[0]["proofNames"] = pnames
                _write_fixture(root, entries)
                errors, _ = check_ieee_traceability.validate_traceability(root)
                self.assertTrue(
                    any("I.A" in e and "proofModule" in e and "proofNames" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_malformed_entries_without_raising(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries: list[object] = _full_valid_entries()
            entries.extend([
                "not_a_dict",
                {"status": "planned", "kind": "leaf"},
                {"id": 123, "status": "implemented", "kind": "leaf"},
            ])
            _write_fixture(root, entries)
            errors, _ = check_ieee_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("JSON object" in e for e in errors), errors)
            self.assertTrue(any("missing or empty 'id'" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "contracts").mkdir(parents=True, exist_ok=True)
            (root / "contracts" / "ieee-traceability.json").write_text("[]\n", encoding="utf-8")
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("top-level JSON value must be an object" in e for e in errors), errors)

    def test_rejects_invalid_basis_and_basis_parity_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["basis"] = "bogus_basis"
            _write_fixture(root, entries)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("basis" in e and "bogus_basis" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(extra_basis="  | .secII_B_leaf => .unsupported\n")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("II.B" in e and "basis mismatch" in e for e in errors), errors)

    def test_rejects_missing_proof_module_and_bad_cross_ref(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofNames"] = ["missing_theorem_name"]
            entries[13]["crossRefs"] = ["nonexistent_id"]
            _write_fixture(root, entries)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            self.assertIn("missing_theorem_name", joined)
            self.assertIn("nonexistent_id", joined)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofModule"] = "CampCite/IEEE/Proofs/MissingProofs.lean"
            _write_fixture(root, entries)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("MissingProofs.lean" in e and "does not exist" in e for e in errors), errors)

    def test_strict_freeze_rejects_planned_and_missing_golden_vectors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[13]["status"] = "planned"
            _write_fixture(root, entries)
            non_strict, _ = check_ieee_traceability.validate_traceability(root, strict_freeze=False)
            self.assertEqual(non_strict, [])
            strict, _ = check_ieee_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("planned" in e for e in strict), strict)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["goldenVectors"] = []
            _write_fixture(root, entries)
            errors, _ = check_ieee_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("II.A" in e for e in errors), errors)

    def test_rejects_outside_paths_traversal_and_symlink_escape(self) -> None:
        cases = (
            ("outside_proof", 0, "proofModule", "CampCite/IEEE/SecI_Numbering.lean", "CampCite/IEEE/Proofs/"),
            ("traversal_proof", 0, "proofModule", "CampCite/IEEE/Proofs/../../Other.lean", "traversal"),
            ("abs_proof", 0, "proofModule", "/etc/passwd", "absolute"),
            ("outside_module", 1, "module", "CampCite/APA7/Plan.lean", "CampCite/IEEE/"),
            ("traversal_module", 1, "module", "CampCite/IEEE/../APA7/Plan.lean", "traversal"),
        )
        for label, idx, field, bad_path, needle in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[idx][field] = bad_path
                _write_fixture(root, entries)
                errors, _ = check_ieee_traceability.validate_traceability(root)
                self.assertTrue(any(needle in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            target = Path(outside) / "Escape.lean"
            target.write_text("theorem ieee_numbering_ok (n : Nat) : n = n := rfl\n", encoding="utf-8")
            _write_fixture(root, _full_valid_entries())
            link = root / "CampCite" / "IEEE" / "Proofs" / "Numbering.lean"
            link.unlink()
            link.symlink_to(target)
            errors, _ = check_ieee_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_ieee_traceability.py"), "--strict-freeze"],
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
