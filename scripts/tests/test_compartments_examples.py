#!/usr/bin/env python3
"""Negative self-tests for Gate 4 worked-example Lean module ban."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import check_compartments  # noqa: E402


def _write_min_repo(root: Path, imports: list[str]) -> None:
    (root / "lakefile.toml").write_text(
        "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n",
        encoding="utf-8",
    )
    (root / "CampCite.lean").write_text(
        "".join(f"import {mod}\n" for mod in imports),
        encoding="utf-8",
    )
    core = root / "CampCite" / "Core.lean"
    core.parent.mkdir(parents=True, exist_ok=True)
    core.write_text("def x : Nat := 1\n", encoding="utf-8")


class TestWorkedExampleLeanBan(unittest.TestCase):
    def test_rejects_examples_module_even_when_imported(self) -> None:
        cases = (
            ("CampCite/CTR13/Proofs/G99_Examples.lean", "CampCite.CTR13.Proofs.G99_Examples"),
            ("CampCite/HarvardAU/Proofs/UNSW_examplesA.lean", "CampCite.HarvardAU.Proofs.UNSW_examplesA"),
            ("CampCite/APA7/Proofs/Ch10_EXAMPLES.lean", "CampCite.APA7.Proofs.Ch10_EXAMPLES"),
            ("CampCite/IEEE/Proofs/II_B_Examples.lean", "CampCite.IEEE.Proofs.II_B_Examples"),
        )
        for rel, mod in cases:
            with self.subTest(module=mod), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _write_min_repo(root, ["CampCite.Core", mod])
                target = root / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("import CampCite.Core\ntheorem ex : True := trivial\n", encoding="utf-8")
                errors, _ = check_compartments.check_repo(root)
                self.assertTrue(
                    any("worked-example Lean module" in e and mod in e for e in errors),
                    errors,
                )

    def test_allows_universal_invariant_proof_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod = "CampCite.CTR13.Proofs.Invariants"
            _write_min_repo(root, ["CampCite.Core", mod])
            target = root / "CampCite" / "CTR13" / "Proofs" / "Invariants.lean"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("import CampCite.Core\ntheorem inv : True := trivial\n", encoding="utf-8")
            errors, _ = check_compartments.check_repo(root)
            self.assertEqual(errors, [], errors)


if __name__ == "__main__":
    unittest.main()
