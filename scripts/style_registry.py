#!/usr/bin/env python3
"""Authoritative multi-style registry (1 compartment : N wire styles) for CampCite gates and tests."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

_GATE_CODE_RE = re.compile(r"^(\d+)([a-z]*)$")


@dataclass(frozen=True)
class StyleSpec:
    compartment: str
    slug: str
    display_name: str
    wire_codec_module: str
    wire_proof_modules: tuple[str, ...]
    wire_schema: str
    traceability_ledger: str
    traceability_script: str
    traceability_gate_code: str
    traceability_summary_label: str
    traceability_line_prefix: str
    golden_vector_gates: tuple[tuple[str, str, str, str], ...]
    wire_styles: tuple[str, ...]
    official_oracle_subdirs: tuple[tuple[str, str], ...]


STYLE_SPECS: tuple[StyleSpec, ...] = (
    StyleSpec(
        compartment="CTR13",
        slug="ctr13",
        display_name="CTR 13th",
        wire_codec_module="CampCite.Export.WireCodec",
        wire_proof_modules=("CampCite.Export.WireProofs",),
        wire_schema="contracts/ctr13-wire-schema.json",
        traceability_ledger="contracts/ctr13-traceability.json",
        traceability_script="scripts/check_traceability.py",
        traceability_gate_code="9",
        traceability_summary_label="Sections covered",
        traceability_line_prefix="check_traceability:",
        golden_vector_gates=(
            (
                "8b",
                "Core golden CLI regression vectors",
                "Core golden CLI vectors",
                "Tests/CoreGoldenVectors.json",
            ),
            (
                "8e",
                "CTR 13th leaf golden CLI vectors",
                "CTR 13th leaf golden CLI vectors",
                "Tests/CTR13LeafVectors.json",
            ),
        ),
        wire_styles=("harvard_ctr",),
        official_oracle_subdirs=(("ctr13", "harvard_ctr"),),
    ),
    StyleSpec(
        compartment="APA7",
        slug="apa7",
        display_name="APA 7th",
        wire_codec_module="CampCite.Export.WireCodecAPA7",
        wire_proof_modules=("CampCite.Export.WireAPA7Proofs",),
        wire_schema="contracts/apa7-wire-schema.json",
        traceability_ledger="contracts/apa7-traceability.json",
        traceability_script="scripts/check_apa7_traceability.py",
        traceability_gate_code="9b",
        traceability_summary_label="APA 7th coverage",
        traceability_line_prefix="check_apa7_traceability:",
        golden_vector_gates=(
            (
                "8c",
                "APA 7th golden CLI regression vectors",
                "APA 7th golden CLI vectors",
                "Tests/APAGoldenVectors.json",
            ),
        ),
        wire_styles=("apa7",),
        official_oracle_subdirs=(("apa7", "apa7"),),
    ),
    StyleSpec(
        compartment="HarvardAU",
        slug="harvard_au",
        display_name="Harvard AU",
        wire_codec_module="CampCite.Export.WireCodecHarvardAU",
        wire_proof_modules=("CampCite.Export.WireHarvardAUProofs",),
        wire_schema="contracts/harvard-au-wire-schema.json",
        traceability_ledger="contracts/harvard-au-traceability.json",
        traceability_script="scripts/check_harvard_au_traceability.py",
        traceability_gate_code="9c",
        traceability_summary_label="Harvard AU coverage",
        traceability_line_prefix="check_harvard_au_traceability:",
        golden_vector_gates=(
            (
                "8d",
                "Harvard AU golden CLI regression vectors",
                "Harvard AU golden CLI vectors",
                "Tests/HarvardAUGoldenVectors.json",
            ),
        ),
        wire_styles=("harvard_au",),
        official_oracle_subdirs=(("unsw", "harvard_au"),),
    ),
    StyleSpec(
        compartment="IEEE",
        slug="ieee",
        display_name="IEEE",
        wire_codec_module="CampCite.Export.WireCodecIEEE",
        wire_proof_modules=("CampCite.Export.WireIEEEProofs",),
        wire_schema="contracts/ieee-wire-schema.json",
        traceability_ledger="contracts/ieee-traceability.json",
        traceability_script="scripts/check_ieee_traceability.py",
        traceability_gate_code="9d",
        traceability_summary_label="IEEE coverage",
        traceability_line_prefix="check_ieee_traceability:",
        golden_vector_gates=(
            (
                "8f",
                "IEEE golden CLI regression vectors",
                "IEEE golden CLI vectors",
                "Tests/IEEEGoldenVectors.json",
            ),
        ),
        wire_styles=("ieee",),
        official_oracle_subdirs=(("ieee", "ieee"),),
    ),
    StyleSpec(
        compartment="Vancouver",
        slug="vancouver",
        display_name="Vancouver",
        wire_codec_module="CampCite.Export.WireCodecVancouver",
        wire_proof_modules=("CampCite.Export.WireVancouverProofs",),
        wire_schema="contracts/vancouver-wire-schema.json",
        traceability_ledger="contracts/vancouver-traceability.json",
        traceability_script="scripts/check_vancouver_traceability.py",
        traceability_gate_code="9e",
        traceability_summary_label="Vancouver coverage",
        traceability_line_prefix="check_vancouver_traceability:",
        golden_vector_gates=(
            (
                "8g",
                "Vancouver golden CLI regression vectors",
                "Vancouver golden CLI vectors",
                "Tests/VancouverGoldenVectors.json",
            ),
        ),
        wire_styles=("vancouver",),
        official_oracle_subdirs=(("vancouver", "vancouver"),),
    ),
    StyleSpec(
        compartment="MLA9",
        slug="mla9",
        display_name="MLA 9th",
        wire_codec_module="CampCite.Export.WireCodecMLA9",
        wire_proof_modules=("CampCite.Export.WireMLA9Proofs",),
        wire_schema="contracts/mla9-wire-schema.json",
        traceability_ledger="contracts/mla9-traceability.json",
        traceability_script="scripts/check_mla9_traceability.py",
        traceability_gate_code="9f",
        traceability_summary_label="MLA 9th coverage",
        traceability_line_prefix="check_mla9_traceability:",
        golden_vector_gates=(
            (
                "8h",
                "MLA 9th golden CLI regression vectors",
                "MLA 9th golden CLI vectors",
                "Tests/MLA9GoldenVectors.json",
            ),
        ),
        wire_styles=("mla9",),
        official_oracle_subdirs=(("mla9", "mla9"),),
    ),
    StyleSpec(
        compartment="Chicago18",
        slug="chicago18",
        display_name="Chicago 18th",
        wire_codec_module="CampCite.Export.WireCodecChicago18",
        wire_proof_modules=("CampCite.Export.WireChicago18Proofs",),
        wire_schema="contracts/chicago18-wire-schema.json",
        traceability_ledger="contracts/chicago18-traceability.json",
        traceability_script="scripts/check_chicago18_traceability.py",
        traceability_gate_code="9g",
        traceability_summary_label="Chicago 18th coverage",
        traceability_line_prefix="check_chicago18_traceability:",
        golden_vector_gates=(
            (
                "8i",
                "Chicago 18th golden CLI regression vectors",
                "Chicago 18th golden CLI vectors",
                "Tests/Chicago18GoldenVectors.json",
            ),
        ),
        wire_styles=("chicago_nb", "chicago_ad"),
        official_oracle_subdirs=(
            ("chicago_nb", "chicago_nb"),
            ("chicago_ad", "chicago_ad"),
        ),
    ),
)


def _gate_sort_key(code: str) -> tuple[int, int, str]:
    match = _GATE_CODE_RE.match(code)
    if match:
        return (int(match.group(1)), len(match.group(2)), match.group(2))
    return (0, len(code), code)


def module_to_lean_path(module_name: str) -> Path:
    return Path(*module_name.split(".")).with_suffix(".lean")


def style_compartments(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(s.compartment for s in specs)


def all_compartments(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return ("Core", *style_compartments(specs), "Export", "CLI")


def style_umbrellas(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(f"CampCite.{s.compartment}" for s in specs)


def pure_prefixes(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return ("CampCite.Core", *style_umbrellas(specs), "CampCite.Export")


def wire_styles(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(w for s in specs for w in s.wire_styles)


def official_oracle_subdirs(
    specs: tuple[StyleSpec, ...] = STYLE_SPECS,
) -> tuple[tuple[str, str], ...]:
    return tuple(pair for s in specs for pair in s.official_oracle_subdirs)


def wire_schema_files(
    specs: tuple[StyleSpec, ...] = STYLE_SPECS,
) -> tuple[tuple[str, str], ...]:
    return tuple((s.slug, s.wire_schema) for s in specs)


def contract_files(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(s.wire_schema for s in specs) + tuple(s.traceability_ledger for s in specs)


def golden_vector_gates(
    specs: tuple[StyleSpec, ...] = STYLE_SPECS,
) -> tuple[tuple[str, str, str, str], ...]:
    gates = [entry for s in specs for entry in s.golden_vector_gates]
    return tuple(sorted(gates, key=lambda item: _gate_sort_key(item[0])))


def golden_vector_files(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[Path, ...]:
    return tuple(Path(rel) for _, _, _, rel in golden_vector_gates(specs))


def wire_codec_modules(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(s.wire_codec_module for s in specs)


def wire_proof_modules(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return tuple(mod for s in specs for mod in s.wire_proof_modules)


def root_imports(specs: tuple[StyleSpec, ...] = STYLE_SPECS) -> tuple[str, ...]:
    return ("CampCite.Core", *style_umbrellas(specs), "CampCite.Export", "CampCite.CLI.Main")


def compartment_allowed(
    specs: tuple[StyleSpec, ...] = STYLE_SPECS,
) -> dict[str, tuple[str, ...]]:
    umbrellas = style_umbrellas(specs)
    allowed: dict[str, tuple[str, ...]] = {"Core": ("CampCite.Core",)}
    for comp in style_compartments(specs):
        allowed[comp] = ("CampCite.Core", f"CampCite.{comp}")
    allowed["Export"] = ("CampCite.Core", *umbrellas, "CampCite.Export")
    allowed["CLI"] = ("CampCite.Core", *umbrellas, "CampCite.Export", "CampCite.CLI")
    return allowed


STYLE_COMPARTMENTS: tuple[str, ...] = style_compartments()
ALL_COMPARTMENTS: tuple[str, ...] = all_compartments()
STYLE_UMBRELLAS: tuple[str, ...] = style_umbrellas()
PURE_PREFIXES: tuple[str, ...] = pure_prefixes()
WIRE_STYLES: tuple[str, ...] = wire_styles()
OFFICIAL_ORACLE_SUBDIRS: tuple[tuple[str, str], ...] = official_oracle_subdirs()
WIRE_SCHEMA_FILES: tuple[tuple[str, str], ...] = wire_schema_files()
CONTRACT_FILES: tuple[str, ...] = contract_files()
GOLDEN_VECTOR_FILES: tuple[Path, ...] = golden_vector_files()
WIRE_CODEC_MODULES: tuple[str, ...] = wire_codec_modules()
WIRE_PROOF_MODULES: tuple[str, ...] = wire_proof_modules()
ROOT_IMPORTS: tuple[str, ...] = root_imports()
