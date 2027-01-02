#!/usr/bin/env python3
"""Negative self-tests for Gate 9f (scripts/check_mla9_traceability.py)."""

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
import check_mla9_traceability  # noqa: E402

LEAF_SPECS: tuple[tuple[str, str, str], ...] = (
    ("5.2_template", ".ch05_2_template", "mla_official"),
    ("5.100_book", ".ch05_100_book", "mla_official"),
    ("5.100_chapter", ".ch05_100_chapter", "mla_official"),
    ("5.100_journal", ".ch05_100_journal", "mla_official"),
    ("5.100_magazine", ".ch05_100_magazine", "mla_official"),
    ("5.100_newspaper", ".ch05_100_newspaper", "mla_official"),
    ("5.100_webpage", ".ch05_100_webpage", "mla_official"),
    ("5.100_film_tv", ".ch05_100_film_tv", "mla_official"),
    ("5.100_audio_video", ".ch05_100_audio_video", "mla_official"),
    ("5.100_social", ".ch05_100_social", "mla_official"),
    ("5.100_thesis", ".ch05_100_thesis", "mla_official"),
    ("5.100_gov_legal", ".ch05_100_gov_legal", "mla_official"),
    ("5.100_interview_comm", ".ch05_100_interview_comm", "mla_official"),
    ("mla_ai", ".mla_ai", "mla_style_center_ai"),
)


def _base_section_lean(
    extra_code: str = "",
    extra_parse: str = "",
    extra_basis: str = "",
    extra_unsup: str = "",
    omit_ids: set[str] | None = None,
) -> str:
    omit = omit_ids or set()
    specs = [s for s in LEAF_SPECS if s[0] not in omit]
    code_arms = "".join(f'  | {ctor} => "{code}"\n' for code, ctor, _ in specs)
    parse_arms = "".join(f'  | "{code}" => some {ctor}\n' for code, ctor, _ in specs)
    return (
        "namespace CampCite.MLA9\n"
        "inductive MLABasis where\n"
        "  | mlaOfficial | mlaStyleCenterAI | unsupported\n"
        "namespace MLASection\n"
        "def code : MLASection → String\n"
        f"{code_arms}{extra_code}"
        "  | .explicitlyUnsupported sectionId => sectionId.val\n\n"
        "def parse : String → Option MLASection\n"
        f"{parse_arms}{extra_parse}"
        "  | _ => none\n\n"
        "def basis : MLASection → MLABasis\n"
        f"{extra_basis}"
        "  | .mla_ai => .mlaStyleCenterAI\n"
        "  | .explicitlyUnsupported _ => .unsupported\n"
        "  | _ => .mlaOfficial\n\n"
        "def isUnsupported : MLASection → Bool\n"
        f"{extra_unsup}"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n"
        "end MLASection\nend CampCite.MLA9\n"
    )


def _entry(
    entry_id: str,
    basis: str = "mla_official",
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
        "title": "Synthetic MLA 9th heading",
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


def _full_valid_entries(omit_ids: set[str] | None = None) -> list[dict[str, object]]:
    omit = omit_ids or set()
    entries = [
        _entry(
            "Ch05_sort",
            basis="mla_official",
            kind="rule",
            status="implemented",
            module="CampCite/MLA9/Ch05_Sort.lean",
            proof_module="CampCite/MLA9/Proofs/SortOrder.lean",
            proof_names=["sortRecords_sorted"],
        )
    ]
    for code, ctor, basis in LEAF_SPECS:
        if code in omit:
            continue
        vec = f"vec_{code.replace('.', '_')}"
        entries.append(
            _entry(
                code,
                basis=basis,
                kind="leaf",
                status="implemented",
                ctor=ctor,
                module="CampCite/MLA9/Ch05_Formats.lean",
                golden_file="Tests/MLA9GoldenVectors.json",
                golden_vectors=[vec],
                source_type="book",
                cross_refs=["5.100_book"] if code == "5.100_chapter" and "5.100_book" not in omit else [],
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
        "handbook": "MLA Handbook, 9th Edition (2021) and MLA Style Center (Aug. 2025)",
        "basesCovered": bases_covered if bases_covered is not None else ["mla_official", "mla_style_center_ai"],
        "copyrightNotice": "Structural metadata only.",
        "entries": entries,
    }
    (root / "contracts" / "mla9-traceability.json").write_text(
        json.dumps(ledger, indent=2), encoding="utf-8"
    )
    sec_path = root / "CampCite" / "MLA9" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(
        section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8"
    )
    stubs = {
        "CampCite/MLA9/Ch05_Sort.lean": "-- stub\n",
        "CampCite/MLA9/Ch05_Formats.lean": "-- stub\n",
        "CampCite/MLA9/Proofs/SortOrder.lean": "theorem sortRecords_sorted (n : Nat) : n = n := rfl\n",
    }
    for rel, content in stubs.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if write_golden:
        write_golden_file(
            root,
            "Tests/MLA9GoldenVectors.json",
            [(f"vec_{code.replace('.', '_')}", [code]) for code, _, _ in LEAF_SPECS],
            style="mla9",
        )


class TestMLA9TraceabilityGate(unittest.TestCase):
    def test_valid_fixture_passes_strict_freeze(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_mla9_traceability.validate_traceability(root, strict_freeze=True)
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], 14)
            self.assertEqual(stats["implemented_leaves"], 14)
            self.assertEqual(stats["planned"], 0)

    def test_rejects_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors, _ = check_mla9_traceability.validate_traceability(Path(tmp))
            self.assertTrue(any("missing" in e for e in errors), errors)

    def test_rejects_missing_leaf_and_unparsed_constructor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .ch05_100_artwork => "5.100_artwork"\n',
                extra_parse='  | "5.100_artwork" => some .ch05_100_artwork\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            self.assertTrue(any("5.100_artwork" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "5.100_journal" => some .ch05_100_journal\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            self.assertTrue(any("5.100_journal" in e and "parse" in e for e in errors), errors)

    def test_rejects_deleted_required_toc_prefix(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries(omit_ids={"5.100_thesis"})
            lean = _base_section_lean(omit_ids={"5.100_thesis"})
            _write_fixture(root, entries, section_lean=lean)
            errors, _ = check_mla9_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("5.100_thesis" in e and "TOC" in e for e in errors), errors)

    def test_rejects_implemented_rule_missing_proof_bindings(self) -> None:
        cases = (
            ("missing_both", None, []),
            ("missing_module", None, ["sortRecords_sorted"]),
            ("empty_names", "CampCite/MLA9/Proofs/SortOrder.lean", []),
        )
        for label, pmod, pnames in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[0]["proofModule"] = pmod
                entries[0]["proofNames"] = pnames
                _write_fixture(root, entries)
                errors, _ = check_mla9_traceability.validate_traceability(root)
                self.assertTrue(
                    any("Ch05_sort" in e and "proofModule" in e and "proofNames" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_invalid_basis_and_basis_parity_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["basis"] = "bogus_basis"
            _write_fixture(root, entries)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            self.assertTrue(any("basis" in e and "bogus_basis" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(extra_basis="  | .ch05_100_book => .mlaStyleCenterAI\n")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            self.assertTrue(any("5.100_book" in e and "basis mismatch" in e for e in errors), errors)

    def test_rejects_missing_proof_theorem_and_bad_cross_ref(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofNames"] = ["missing_theorem_name"]
            entries[3]["crossRefs"] = ["nonexistent_id"]
            _write_fixture(root, entries)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            joined = "\n".join(errors)
            self.assertIn("missing_theorem_name", joined)
            self.assertIn("nonexistent_id", joined)

    def test_strict_freeze_rejects_planned_and_missing_golden_vectors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[2]["status"] = "planned"
            _write_fixture(root, entries)
            non_strict, _ = check_mla9_traceability.validate_traceability(root, strict_freeze=False)
            self.assertEqual(non_strict, [])
            strict, _ = check_mla9_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("planned" in e for e in strict), strict)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["goldenVectors"] = []
            _write_fixture(root, entries)
            errors, _ = check_mla9_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("5.2_template" in e for e in errors), errors)

    def test_rejects_outside_paths_traversal_and_symlink_escape(self) -> None:
        cases = (
            ("outside_proof", 0, "proofModule", "CampCite/MLA9/Ch05_Sort.lean", "CampCite/MLA9/Proofs/"),
            ("traversal_proof", 0, "proofModule", "CampCite/MLA9/Proofs/../../Other.lean", "traversal"),
            ("abs_proof", 0, "proofModule", "/etc/passwd", "absolute"),
            ("outside_module", 1, "module", "CampCite/APA7/Plan.lean", "CampCite/MLA9/"),
        )
        for label, idx, field, bad_path, needle in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                entries = _full_valid_entries()
                entries[idx][field] = bad_path
                _write_fixture(root, entries)
                errors, _ = check_mla9_traceability.validate_traceability(root)
                self.assertTrue(any(needle in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            target = Path(outside) / "Escape.lean"
            target.write_text("theorem sortRecords_sorted (n : Nat) : n = n := rfl\n", encoding="utf-8")
            _write_fixture(root, _full_valid_entries())
            link = root / "CampCite" / "MLA9" / "Proofs" / "SortOrder.lean"
            link.unlink()
            link.symlink_to(target)
            errors, _ = check_mla9_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_mla9_traceability.py"), "--strict-freeze"],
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
