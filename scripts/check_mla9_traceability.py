#!/usr/bin/env python3
"""Gate 9f: Verify parity of contracts/mla9-traceability.json with MLASection and proofs."""

from __future__ import annotations

from pathlib import Path

from traceability_basis import (
    BasisTraceabilityConfig,
    run_basis_traceability_cli,
    validate_basis_traceability,
)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_GOLDEN_FILES = ("Tests/MLA9GoldenVectors.json",)
REQUIRED_TOC_PREFIXES = (
    "5.2_template",
    "5.100_book",
    "5.100_chapter",
    "5.100_journal",
    "5.100_magazine",
    "5.100_newspaper",
    "5.100_webpage",
    "5.100_film_tv",
    "5.100_audio_video",
    "5.100_social",
    "5.100_thesis",
    "5.100_gov_legal",
    "5.100_interview_comm",
    "mla_ai",
)

CONFIG = BasisTraceabilityConfig(
    gate_name="check_mla9_traceability",
    description=__doc__ or "",
    ledger_rel=Path("contracts") / "mla9-traceability.json",
    style_dir=Path("CampCite") / "MLA9",
    section_files=("Section.lean",),
    section_type_label="MLASection",
    proof_prefix="CampCite/MLA9/Proofs",
    module_prefix="CampCite/MLA9",
    allowed_golden_files=ALLOWED_GOLDEN_FILES,
    expected_style="mla9",
    valid_bases=frozenset({"mla_official", "mla_style_center_ai"}),
    required_bases=frozenset({"mla_official", "mla_style_center_ai"}),
    lean_basis_map=(
        (".mlaOfficial", "mla_official"),
        (".mlaStyleCenterAI", "mla_style_center_ai"),
        (".unsupported", "unsupported"),
    ),
    fix_hint=(
        "Fix: align contracts/mla9-traceability.json with CampCite/MLA9/Section.lean, "
        "Proofs/*.lean, and Tests/MLA9GoldenVectors.json."
    ),
    allow_wildcard_basis=True,
    require_rule_proofs=True,
    required_toc_prefixes=REQUIRED_TOC_PREFIXES,
)


def validate_traceability(root: Path, strict_freeze: bool = False) -> tuple[list[str], dict[str, object]]:
    return validate_basis_traceability(root, CONFIG, strict_freeze=strict_freeze)


def main(argv: list[str] | None = None) -> int:
    return run_basis_traceability_cli(CONFIG, ROOT, argv)


if __name__ == "__main__":
    raise SystemExit(main())
