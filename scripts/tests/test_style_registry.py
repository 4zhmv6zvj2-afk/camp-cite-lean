#!/usr/bin/env python3
"""Mutation-killing tests for scripts/style_registry.py."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import style_registry as sr  # noqa: E402

PURE_PREFIXES_RE = re.compile(r"purePrefixes\s*:\s*Array\s+String\s*:=\s*#\[([^\]]+)\]", re.DOTALL)
QUOTED_STR_RE = re.compile(r'"([^"]+)"')


class TestStyleRegistry(unittest.TestCase):
    def test_disk_style_compartments_match_registry(self) -> None:
        camp_dir = ROOT / "CampCite"
        non_style = {"Core", "Export", "CLI"}
        on_disk = sorted(p.stem for p in camp_dir.glob("*.lean") if p.stem not in non_style)
        self.assertGreater(len(on_disk), 0)
        self.assertEqual(set(on_disk), set(sr.STYLE_COMPARTMENTS))

    def test_registry_identifiers_are_unique(self) -> None:
        specs = sr.STYLE_SPECS
        self.assertGreater(len(specs), 0)
        compartments = [s.compartment for s in specs]
        slugs = [s.slug for s in specs]
        wire_styles = [w for s in specs for w in s.wire_styles]
        oracle_dirs = [d for s in specs for d, _ in s.official_oracle_subdirs]
        trace_codes = [s.traceability_gate_code for s in specs]
        golden_codes = [code for s in specs for code, _, _, _ in s.golden_vector_gates]
        golden_paths = [rel for s in specs for _, _, _, rel in s.golden_vector_gates]
        for label, values in (
            ("compartment", compartments),
            ("slug", slugs),
            ("wire_styles", wire_styles),
            ("official_oracle_subdirs", oracle_dirs),
            ("traceability_gate_code", trace_codes),
            ("golden_gate_code", golden_codes),
            ("golden_path", golden_paths),
        ):
            with self.subTest(field=label):
                self.assertEqual(len(values), len(set(values)), f"duplicate {label}: {values}")
        for spec in specs:
            self.assertGreater(len(spec.wire_styles), 0)
            for subdir, target_style in spec.official_oracle_subdirs:
                self.assertTrue(bool(subdir))
                self.assertIn(target_style, spec.wire_styles)

    def test_audit_axioms_pure_prefixes_match_registry(self) -> None:
        src = (ROOT / "Tools" / "AuditAxioms.lean").read_text(encoding="utf-8")
        match = PURE_PREFIXES_RE.search(src)
        self.assertIsNotNone(match, "Tools/AuditAxioms.lean missing purePrefixes default")
        assert match is not None
        parsed = tuple(QUOTED_STR_RE.findall(match.group(1)))
        self.assertEqual(parsed, sr.PURE_PREFIXES)

    def test_all_registered_paths_and_lean_modules_exist_on_disk(self) -> None:
        self.assertGreater(len(sr.STYLE_SPECS), 0)
        for spec in sr.STYLE_SPECS:
            with self.subTest(compartment=spec.compartment):
                self.assertTrue((ROOT / "CampCite" / f"{spec.compartment}.lean").is_file())
                self.assertTrue((ROOT / spec.wire_schema).is_file(), spec.wire_schema)
                self.assertTrue((ROOT / spec.traceability_ledger).is_file(), spec.traceability_ledger)
                self.assertTrue((ROOT / spec.traceability_script).is_file(), spec.traceability_script)
                codec_path = ROOT / sr.module_to_lean_path(spec.wire_codec_module)
                self.assertTrue(codec_path.is_file(), str(codec_path))
                for pmod in spec.wire_proof_modules:
                    ppath = ROOT / sr.module_to_lean_path(pmod)
                    self.assertTrue(ppath.is_file(), str(ppath))
                for _code, _label, _title, rel in spec.golden_vector_gates:
                    self.assertTrue((ROOT / rel).is_file(), rel)

    def test_one_compartment_to_many_wire_styles_derivation(self) -> None:
        chicago = sr.StyleSpec(
            compartment="Chicago18",
            slug="chicago18",
            display_name="Chicago 18th",
            wire_codec_module="CampCite.Export.WireCodecChicago18",
            wire_proof_modules=("CampCite.Export.WireChicago18Proofs",),
            wire_schema="contracts/chicago18-wire-schema.json",
            traceability_ledger="contracts/chicago18-traceability.json",
            traceability_script="scripts/check_chicago18_traceability.py",
            traceability_gate_code="9z",
            traceability_summary_label="Chicago 18th coverage",
            traceability_line_prefix="check_chicago18_traceability:",
            golden_vector_gates=(
                (
                    "8z",
                    "Chicago 18th golden CLI regression vectors",
                    "Chicago 18th golden CLI vectors",
                    "Tests/Chicago18GoldenVectors.json",
                ),
            ),
            wire_styles=("chicago_nb", "chicago_ad"),
            official_oracle_subdirs=(
                ("chicago-nb", "chicago_nb"),
                ("chicago-ad", "chicago_ad"),
            ),
        )
        extended = sr.STYLE_SPECS + (chicago,)

        self.assertEqual(sr.style_compartments(extended), sr.STYLE_COMPARTMENTS + ("Chicago18",))
        self.assertEqual(
            sr.all_compartments(extended),
            ("Core", *sr.STYLE_COMPARTMENTS, "Chicago18", "Export", "CLI"),
        )
        self.assertEqual(
            sr.pure_prefixes(extended),
            ("CampCite.Core", *sr.STYLE_UMBRELLAS, "CampCite.Chicago18", "CampCite.Export"),
        )
        self.assertEqual(sr.wire_styles(extended), sr.WIRE_STYLES + ("chicago_nb", "chicago_ad"))
        self.assertEqual(
            sr.official_oracle_subdirs(extended),
            sr.OFFICIAL_ORACLE_SUBDIRS + (("chicago-nb", "chicago_nb"), ("chicago-ad", "chicago_ad")),
        )
        self.assertEqual(
            sr.wire_schema_files(extended),
            sr.WIRE_SCHEMA_FILES + (("chicago18", "contracts/chicago18-wire-schema.json"),),
        )
        self.assertEqual(len(sr.contract_files(extended)), len(sr.CONTRACT_FILES) + 2)
        self.assertIn("contracts/chicago18-wire-schema.json", sr.contract_files(extended))
        self.assertIn("contracts/chicago18-traceability.json", sr.contract_files(extended))
        self.assertEqual(
            sr.golden_vector_files(extended),
            sr.GOLDEN_VECTOR_FILES + (Path("Tests") / "Chicago18GoldenVectors.json",),
        )
        self.assertEqual(
            sr.root_imports(extended),
            ("CampCite.Core", *sr.STYLE_UMBRELLAS, "CampCite.Chicago18", "CampCite.Export", "CampCite.CLI.Main"),
        )

        allowed = sr.compartment_allowed(extended)
        self.assertEqual(allowed["Chicago18"], ("CampCite.Core", "CampCite.Chicago18"))
        self.assertIn("CampCite.Chicago18", allowed["Export"])
        self.assertIn("CampCite.Chicago18", allowed["CLI"])
        self.assertNotIn("CampCite.Chicago18", allowed["CTR13"])


if __name__ == "__main__":
    unittest.main()
