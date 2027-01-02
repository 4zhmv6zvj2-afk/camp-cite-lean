#!/usr/bin/env python3
"""Negative self-tests for Gate 9e (scripts/check_vancouver_traceability.py)."""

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
import check_vancouver_traceability  # noqa: E402

TOC_CODES = check_vancouver_traceability.REQUIRED_TOC_PREFIXES


def _base_section_lean(
    extra_code: str = "",
    extra_parse: str = "",
    extra_basis: str = "",
    extra_unsup: str = "",
    omit_codes: set[str] | None = None,
) -> str:
    omit = omit_codes or set()
    codes = [c for c in TOC_CODES if c not in omit]
    code_arms = "".join(f'  | .leaf_{c.lower()} => "{c}"\n' for c in codes)
    parse_arms = "".join(f'  | "{c}" => some .leaf_{c.lower()}\n' for c in codes)
    return (
        "namespace CampCite.Vancouver\n"
        "inductive VancouverBasis where\n"
        "  | citingMedicine | unsupported\n"
        "namespace VancouverSection\n"
        "def code : VancouverSection → String\n"
        f"{code_arms}{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse : String → Option VancouverSection\n"
        f"{parse_arms}{extra_parse}"
        "  | _ => none\n\n"
        "def basis : VancouverSection → VancouverBasis\n"
        f"{extra_basis}"
        "  | .explicitlyUnsupported _ => .unsupported\n"
        "  | _ => .citingMedicine\n\n"
        "def isUnsupported : VancouverSection → Bool\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n"
        "end VancouverSection\nend CampCite.Vancouver\n"
    )


def _entry(
    entry_id: str,
    basis: str = "citing_medicine_2e",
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
        "title": "Synthetic Vancouver heading",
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


def _full_valid_entries(omit_codes: set[str] | None = None) -> list[dict[str, object]]:
    omit = omit_codes or set()
    entries = [
        _entry(
            "ICMJE_numbering",
            kind="rule",
            status="implemented",
            module="CampCite/Vancouver/InText_Numbering.lean",
            proof_module="CampCite/Vancouver/Proofs/Numbering.lean",
            proof_names=["vancouver_numbering_ok"],
        )
    ]
    for c in TOC_CODES:
        if c in omit:
            continue
        entries.append(
            _entry(
                c,
                kind="leaf",
                status="implemented",
                ctor=f".leaf_{c.lower()}",
                module=f"CampCite/Vancouver/Sections/{c}_Leaf.lean",
                golden_file="Tests/VancouverGoldenVectors.json",
                golden_vectors=[f"vec_{c.lower()}"],
                source_type="journal",
                cross_refs=["CM02"] if c == "CM01" and "CM02" not in omit else [],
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
        "handbook": "NLM Citing Medicine, 2nd ed. / ICMJE Recommendations",
        "basesCovered": bases_covered if bases_covered is not None else ["citing_medicine_2e"],
        "copyrightNotice": "Structural metadata only.",
        "entries": entries,
    }
    (root / "contracts" / "vancouver-traceability.json").write_text(
        json.dumps(ledger, indent=2), encoding="utf-8"
    )
    sec_path = root / "CampCite" / "Vancouver" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(
        section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8"
    )
    stubs = {
        "CampCite/Vancouver/InText_Numbering.lean": "-- stub\n",
        "CampCite/Vancouver/Proofs/Numbering.lean": "theorem vancouver_numbering_ok (n : Nat) : n = n := rfl\n",
    }
    for c in TOC_CODES:
        stubs[f"CampCite/Vancouver/Sections/{c}_Leaf.lean"] = "-- stub\n"
    for rel, content in stubs.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if write_golden:
        write_golden_file(
            root,
            "Tests/VancouverGoldenVectors.json",
            [(f"vec_{c.lower()}", [c]) for c in TOC_CODES],
            style="vancouver",
        )


class TestVancouverTraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_strict_freeze(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_vancouver_traceability.validate_traceability(root, strict_freeze=True)
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], len(TOC_CODES))
            self.assertEqual(stats["implemented_leaves"], len(TOC_CODES))
            self.assertEqual(stats["planned"], 0)

    def test_rejects_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors, _ = check_vancouver_traceability.validate_traceability(Path(tmp))
            self.assertTrue(any("missing" in e for e in errors), errors)

    def test_rejects_missing_leaf_and_unparsed_constructor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .ch02_chapter => "CM02_chapter"\n',
                extra_parse='  | "CM02_chapter" => some .ch02_chapter\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_vancouver_traceability.validate_traceability(root)
            self.assertTrue(any("CM02_chapter" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "CM01" => some .leaf_cm01\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_vancouver_traceability.validate_traceability(root)
            self.assertTrue(any("CM01" in e and "parse" in e for e in errors), errors)

    def test_rejects_deleted_toc_chapter_even_when_section_and_ledger_agree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries(omit_codes={"CM13"})
            lean = _base_section_lean(omit_codes={"CM13"})
            _write_fixture(root, entries, section_lean=lean)
            errors, _ = check_vancouver_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("CM13" in e and "TOC" in e for e in errors), errors)

    def test_rejects_implemented_rule_missing_proof_bindings(self) -> None:
        for label, pmod, pnames in (
            ("missing_both", None, []),
            ("missing_module", None, ["vancouver_numbering_ok"]),
            ("empty_names", "CampCite/Vancouver/Proofs/Numbering.lean", []),
        ):
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[0]["proofModule"] = pmod
                entries[0]["proofNames"] = pnames
                _write_fixture(root, entries)
                errors, _ = check_vancouver_traceability.validate_traceability(root)
                self.assertTrue(
                    any("ICMJE_numbering" in e and "proofModule" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_basis_mismatch_missing_proof_and_strict_freeze_planned(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(extra_basis="  | .leaf_cm01 => .unsupported\n")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_vancouver_traceability.validate_traceability(root)
            self.assertTrue(any("CM01" in e and "basis mismatch" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofNames"] = ["missing_theorem_name"]
            entries[1]["status"] = "planned"
            _write_fixture(root, entries)
            strict, _ = check_vancouver_traceability.validate_traceability(root, strict_freeze=True)
            joined = "\n".join(strict)
            self.assertIn("missing_theorem_name", joined)
            self.assertIn("planned", joined)

    def test_rejects_path_traversal_and_symlink_escape(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofModule"] = "CampCite/Vancouver/Proofs/../../Other.lean"
            entries[1]["module"] = "CampCite/IEEE/Plan.lean"
            _write_fixture(root, entries)
            errors, _ = check_vancouver_traceability.validate_traceability(root)
            self.assertTrue(any("traversal" in e for e in errors), errors)
            self.assertTrue(any("CampCite/Vancouver/" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            target = Path(outside) / "Escape.lean"
            target.write_text("theorem vancouver_numbering_ok (n : Nat) : n = n := rfl\n", encoding="utf-8")
            _write_fixture(root, _full_valid_entries())
            link = root / "CampCite" / "Vancouver" / "Proofs" / "Numbering.lean"
            link.unlink()
            link.symlink_to(target)
            errors, _ = check_vancouver_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_vancouver_traceability.py"), "--strict-freeze"],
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
