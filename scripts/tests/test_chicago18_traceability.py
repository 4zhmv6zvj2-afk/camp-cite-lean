#!/usr/bin/env python3
"""Negative self-tests for Gate 9g (scripts/check_chicago18_traceability.py)."""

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
import check_chicago18_traceability  # noqa: E402

ALL_SECTIONS = check_chicago18_traceability.REQUIRED_TOC_PREFIXES


def _base_section_lean(
    extra_code: str = "",
    extra_parse: str = "",
    extra_basis: str = "",
    omit: set[str] | None = None,
) -> str:
    skip = omit or set()
    secs = [s for s in ALL_SECTIONS if s not in skip]
    code_arms = "".join(f'  | .{s} => "{s}"\n' for s in secs)
    parse_arms = "".join(f'  | "{s}" => some .{s}\n' for s in secs)
    return (
        "namespace CampCite.Chicago18\n"
        "inductive ChicagoBasis where\n"
        "  | cmos18Ch13 | cmos18Ch14 | cmos18QuickGuide | unsupported\n"
        "namespace Chicago18Section\n"
        "def code : Chicago18Section → String\n"
        f"{code_arms}{extra_code}"
        "  | .explicitlyUnsupported sid => sid.val\n\n"
        "def parse : String → Option Chicago18Section\n"
        f"{parse_arms}{extra_parse}"
        "  | _ => none\n\n"
        "def basis : Chicago18Section → ChicagoBasis\n"
        f"{extra_basis}"
        "  | .explicitlyUnsupported _ => .unsupported\n"
        "  | _ => .cmos18Ch14\n\n"
        "def isUnsupported : Chicago18Section → Bool\n"
        "  | .explicitlyUnsupported _ => true\n"
        "  | _ => false\n"
        "end Chicago18Section\nend CampCite.Chicago18\n"
    )


def _entry(
    entry_id: str,
    basis: str = "cmos18_ch14",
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
        "title": "Synthetic Chicago 18th heading",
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


def _full_valid_entries(omit: set[str] | None = None) -> list[dict[str, object]]:
    skip = omit or set()
    entries: list[dict[str, object]] = [
        _entry(
            "Ch13_ordering",
            basis="cmos18_ch13",
            kind="rule",
            status="implemented",
            module="CampCite/Chicago18/Ch13_Ordering.lean",
            proof_module="CampCite/Chicago18/Proofs/Ordering.lean",
            proof_names=["chicago_ordering_ok"],
        )
    ]
    for idx, sec in enumerate(ALL_SECTIONS):
        if sec in skip:
            continue
        vec_name = f"vec_nb_{sec}" if idx % 2 == 0 else f"vec_ad_{sec}"
        entries.append(
            _entry(
                sec,
                basis="cmos18_ch14",
                kind="leaf",
                status="implemented",
                ctor=f".{sec}",
                module="CampCite/Chicago18/Sections/Ch14_Books.lean",
                golden_file="Tests/Chicago18GoldenVectors.json",
                golden_vectors=[vec_name],
                source_type="book",
                cross_refs=["ch14_book"] if sec == "ch14_journal" and "ch14_book" not in skip else [],
            )
        )
    return entries


def _write_mixed_golden(root: Path, override_style: dict[str, str | None] | None = None) -> None:
    overrides = override_style or {}
    vec_objs = []
    for idx, sec in enumerate(ALL_SECTIONS):
        vec_name = f"vec_nb_{sec}" if idx % 2 == 0 else f"vec_ad_{sec}"
        default_style = "chicago_nb" if idx % 2 == 0 else "chicago_ad"
        style = overrides.get(vec_name, default_style)
        inp: dict[str, object] = {
            "schemaVersion": 1,
            "records": [{"id": f"r_{idx}", "section": sec}],
            "clusters": [],
        }
        if style is not None:
            inp["style"] = style
        vec_objs.append(
            {
                "name": vec_name,
                "category": "synthetic",
                "input": inp,
                "expectedVerdict": "ready",
                "expectedClusters": [],
                "expectedBibliography": [],
                "expectedDiagnosticCodes": [],
            }
        )
    path = root / "Tests" / "Chicago18GoldenVectors.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"schemaVersion": 1, "vectors": vec_objs}, indent=2), encoding="utf-8")


def _write_fixture(
    root: Path,
    entries: list[object],
    section_lean: str | None = None,
    override_style: dict[str, str | None] | None = None,
    single_style: str | None = None,
) -> None:
    (root / "contracts").mkdir(parents=True, exist_ok=True)
    ledger = {
        "schemaVersion": 1,
        "handbook": "Chicago Manual of Style, 18th Edition",
        "basesCovered": ["cmos18_ch13", "cmos18_ch14", "cmos18_quick_guide"],
        "copyrightNotice": "Structural metadata only.",
        "entries": entries,
    }
    (root / "contracts" / "chicago18-traceability.json").write_text(
        json.dumps(ledger, indent=2), encoding="utf-8"
    )
    sec_path = root / "CampCite" / "Chicago18" / "Section.lean"
    sec_path.parent.mkdir(parents=True, exist_ok=True)
    sec_path.write_text(
        section_lean if section_lean is not None else _base_section_lean(), encoding="utf-8"
    )
    stubs = {
        "CampCite/Chicago18/Ch13_Ordering.lean": "-- stub\n",
        "CampCite/Chicago18/Sections/Ch14_Books.lean": "-- stub\n",
        "CampCite/Chicago18/Proofs/Ordering.lean": "theorem chicago_ordering_ok (n : Nat) : n + 0 = n := rfl\n",
    }
    for rel, content in stubs.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if single_style is not None:
        vecs = [(f"vec_nb_{s}" if i % 2 == 0 else f"vec_ad_{s}", [s]) for i, s in enumerate(ALL_SECTIONS)]
        write_golden_file(root, "Tests/Chicago18GoldenVectors.json", vecs, style=single_style)
    else:
        _write_mixed_golden(root, override_style=override_style)


class TestChicago18TraceabilityGate(unittest.TestCase):
    def test_accepts_both_chicago_nb_and_chicago_ad_vectors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries())
            errors, stats = check_chicago18_traceability.validate_traceability(root, strict_freeze=True)
            self.assertEqual(errors, [])
            self.assertEqual(stats["frozen_ctors"], len(ALL_SECTIONS))
            self.assertEqual(stats["implemented_leaves"], len(ALL_SECTIONS))
            self.assertEqual(stats["planned"], 0)

    def test_rejects_wrong_or_missing_vector_style(self) -> None:
        for label, bad_style in (("apa7", "apa7"), ("none", None), ("ieee", "ieee")):
            with self.subTest(style=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _write_fixture(root, _full_valid_entries(), override_style={"vec_nb_ch14_book": bad_style})
                errors, _ = check_chicago18_traceability.validate_traceability(root, strict_freeze=True)
                self.assertTrue(
                    any("vec_nb_ch14_book" in e and "style" in e for e in errors),
                    f"{label}: {errors}",
                )

    def test_rejects_missing_leaf_and_unparsed_ctor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(
                extra_code='  | .ch14_extra => "ch14_extra"\n',
                extra_parse='  | "ch14_extra" => some .ch14_extra\n',
            )
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("ch14_extra" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean().replace('  | "ch14_journal" => some .ch14_journal\n', "")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("ch14_journal" in e and "parse" in e for e in errors), errors)

    def test_rejects_deleted_toc_section_and_missing_rule_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_fixture(root, _full_valid_entries(omit={"ch14_generative_ai"}),
                           section_lean=_base_section_lean(omit={"ch14_generative_ai"}))
            errors, _ = check_chicago18_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("ch14_generative_ai" in e and "TOC" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofNames"] = []
            _write_fixture(root, entries)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("Ch13_ordering" in e and "proofNames" in e for e in errors), errors)

    def test_rejects_basis_mismatch_and_strict_freeze_planned(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = _base_section_lean(extra_basis="  | .ch14_book => .cmos18Ch13\n")
            _write_fixture(root, _full_valid_entries(), section_lean=lean)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("ch14_book" in e and "basis mismatch" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[1]["status"] = "planned"
            _write_fixture(root, entries)
            errors, _ = check_chicago18_traceability.validate_traceability(root, strict_freeze=True)
            self.assertTrue(any("planned" in e for e in errors), errors)

    def test_rejects_path_traversal_and_symlink_escape(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entries = _full_valid_entries()
            entries[0]["proofModule"] = "CampCite/Chicago18/Proofs/../../Other.lean"
            _write_fixture(root, entries)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("traversal" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as outside:
            root = Path(tmp)
            target = Path(outside) / "Escape.lean"
            target.write_text("theorem chicago_ordering_ok (n : Nat) : n + 0 = n := rfl\n", encoding="utf-8")
            _write_fixture(root, _full_valid_entries())
            link = root / "CampCite" / "Chicago18" / "Proofs" / "Ordering.lean"
            link.unlink()
            link.symlink_to(target)
            errors, _ = check_chicago18_traceability.validate_traceability(root)
            self.assertTrue(any("symlink" in e for e in errors), errors)

    def test_cli_strict_freeze_passes_on_repo(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "check_chicago18_traceability.py"), "--strict-freeze"],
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
