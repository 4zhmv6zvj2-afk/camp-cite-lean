#!/usr/bin/env python3
"""Gate 9e: Verify parity of contracts/chicago18-traceability.json with Chicago18Section and proofs."""

from __future__ import annotations

from pathlib import Path

from traceability_basis import (
    BasisTraceabilityConfig,
    run_basis_traceability_cli,
    validate_basis_traceability,
)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_GOLDEN_FILES = ("Tests/Chicago18GoldenVectors.json",)
REQUIRED_TOC_PREFIXES = (
    "ch14_book",
    "ch14_ebook",
    "ch14_edited_book",
    "ch14_book_chapter",
    "ch14_translated_book",
    "ch14_multivolume",
    "ch14_journal",
    "ch14_magazine",
    "ch14_newspaper",
    "ch14_book_review",
    "ch14_website",
    "ch14_blog",
    "ch14_social",
    "ch14_personal_comm",
    "ch14_generative_ai",
    "ch14_thesis",
    "ch14_conference_paper",
    "ch14_report",
    "ch14_audiovisual",
    "ch14_dataset_software",
    "ch14_encyclopedia",
    "ch14_legal_case",
    "ch14_statute",
    "ch14_secondary",
)

CONFIG = BasisTraceabilityConfig(
    gate_name="check_chicago18_traceability",
    description=__doc__ or "",
    ledger_rel=Path("contracts") / "chicago18-traceability.json",
    style_dir=Path("CampCite") / "Chicago18",
    section_files=("Section.lean",),
    section_type_label="Chicago18Section",
    proof_prefix="CampCite/Chicago18/Proofs",
    module_prefix="CampCite/Chicago18",
    allowed_golden_files=ALLOWED_GOLDEN_FILES,
    expected_style=frozenset({"chicago_nb", "chicago_ad"}),
    valid_bases=frozenset({"cmos18_ch13", "cmos18_ch14", "cmos18_quick_guide"}),
    required_bases=frozenset({"cmos18_ch13", "cmos18_ch14"}),
    lean_basis_map=(
        (".cmos18Ch13", "cmos18_ch13"),
        (".cmos18Ch14", "cmos18_ch14"),
        (".cmos18QuickGuide", "cmos18_quick_guide"),
        (".unsupported", "unsupported"),
    ),
    fix_hint=(
        "Fix: align contracts/chicago18-traceability.json with CampCite/Chicago18/Section.lean, "
        "Proofs/*.lean, and Tests/Chicago18GoldenVectors.json."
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
