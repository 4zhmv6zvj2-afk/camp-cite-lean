#!/usr/bin/env python3
"""Gate 9c: Verify parity of contracts/harvard-au-traceability.json with HarvardAUSection and proofs."""

from __future__ import annotations

from pathlib import Path

from traceability_basis import (
    BasisTraceabilityConfig,
    run_basis_traceability_cli,
    validate_basis_traceability,
)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_GOLDEN_FILES = ("Tests/HarvardAUGoldenVectors.json",)

CONFIG = BasisTraceabilityConfig(
    gate_name="check_harvard_au_traceability",
    description=__doc__ or "",
    ledger_rel=Path("contracts") / "harvard-au-traceability.json",
    style_dir=Path("CampCite") / "HarvardAU",
    section_files=("Section.lean",),
    section_type_label="HarvardAUSection",
    proof_prefix="CampCite/HarvardAU/Proofs",
    module_prefix="CampCite/HarvardAU",
    allowed_golden_files=ALLOWED_GOLDEN_FILES,
    expected_style="harvard_au",
    valid_bases=frozenset({"unsw_official", "agps6", "apa_adaptation", "aglc_adaptation"}),
    required_bases=frozenset({"unsw_official", "agps6", "apa_adaptation", "aglc_adaptation"}),
    lean_basis_map=(
        (".unswOfficial", "unsw_official"),
        (".agps6", "agps6"),
        (".apaAdaptation", "apa_adaptation"),
        (".aglcAdaptation", "aglc_adaptation"),
        (".unsupported", "unsupported"),
    ),
    fix_hint=(
        "Fix: align contracts/harvard-au-traceability.json with CampCite/HarvardAU/Section.lean, "
        "Proofs/*.lean, and Tests/HarvardAUGoldenVectors.json."
    ),
    allow_wildcard_basis=False,
    require_rule_proofs=True,
)


def validate_traceability(root: Path, strict_freeze: bool = False) -> tuple[list[str], dict[str, object]]:
    return validate_basis_traceability(root, CONFIG, strict_freeze=strict_freeze)


def main(argv: list[str] | None = None) -> int:
    return run_basis_traceability_cli(CONFIG, ROOT, argv)


if __name__ == "__main__":
    raise SystemExit(main())
