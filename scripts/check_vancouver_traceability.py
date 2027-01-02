#!/usr/bin/env python3
"""Gate 9e: Verify parity of contracts/vancouver-traceability.json with VancouverSection and proofs."""

from __future__ import annotations

from pathlib import Path

from traceability_basis import (
    BasisTraceabilityConfig,
    run_basis_traceability_cli,
    validate_basis_traceability,
)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_GOLDEN_FILES = ("Tests/VancouverGoldenVectors.json",)
REQUIRED_TOC_PREFIXES = (
    "CM01",
    "CM02",
    "CM03",
    "CM04",
    "CM05",
    "CM07",
    "CM08",
    "CM09",
    "CM10",
    "CM11",
    "CM12",
    "CM13",
    "CM14",
    "CM15",
    "CM18",
    "CM22",
    "CM23",
    "CM24",
    "CM25",
    "CM26",
)

CONFIG = BasisTraceabilityConfig(
    gate_name="check_vancouver_traceability",
    description=__doc__ or "",
    ledger_rel=Path("contracts") / "vancouver-traceability.json",
    style_dir=Path("CampCite") / "Vancouver",
    section_files=("Section.lean",),
    section_type_label="VancouverSection",
    proof_prefix="CampCite/Vancouver/Proofs",
    module_prefix="CampCite/Vancouver",
    allowed_golden_files=ALLOWED_GOLDEN_FILES,
    expected_style="vancouver",
    valid_bases=frozenset({"citing_medicine_2e"}),
    required_bases=frozenset({"citing_medicine_2e"}),
    lean_basis_map=(
        (".citingMedicine", "citing_medicine_2e"),
        (".unsupported", "unsupported"),
    ),
    fix_hint=(
        "Fix: align contracts/vancouver-traceability.json with CampCite/Vancouver/Section.lean, "
        "Proofs/*.lean, and Tests/VancouverGoldenVectors.json."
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
