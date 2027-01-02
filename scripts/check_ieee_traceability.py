#!/usr/bin/env python3
"""Gate 9d: Verify parity of contracts/ieee-traceability.json with IEEESection and proofs."""

from __future__ import annotations

from pathlib import Path

from traceability_basis import (
    BasisTraceabilityConfig,
    run_basis_traceability_cli,
    validate_basis_traceability,
)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_GOLDEN_FILES = ("Tests/IEEEGoldenVectors.json",)
REQUIRED_TOC_PREFIXES = tuple(f"II.{ch}" for ch in "ABCDEFGHIJKLMNOPQRST")

CONFIG = BasisTraceabilityConfig(
    gate_name="check_ieee_traceability",
    description=__doc__ or "",
    ledger_rel=Path("contracts") / "ieee-traceability.json",
    style_dir=Path("CampCite") / "IEEE",
    section_files=("Section.lean",),
    section_type_label="IEEESection",
    proof_prefix="CampCite/IEEE/Proofs",
    module_prefix="CampCite/IEEE",
    allowed_golden_files=ALLOWED_GOLDEN_FILES,
    expected_style="ieee",
    valid_bases=frozenset({"ieee_official"}),
    required_bases=frozenset({"ieee_official"}),
    lean_basis_map=(
        (".ieeeOfficial", "ieee_official"),
        (".unsupported", "unsupported"),
    ),
    fix_hint=(
        "Fix: align contracts/ieee-traceability.json with CampCite/IEEE/Section.lean, "
        "Proofs/*.lean, and Tests/IEEEGoldenVectors.json."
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
