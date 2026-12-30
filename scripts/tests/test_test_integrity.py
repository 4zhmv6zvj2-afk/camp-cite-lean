#!/usr/bin/env python3
"""Negative mutation-killing self-tests for Gate 7b (scripts/check_test_integrity.py)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import check_test_integrity as cti  # noqa: E402


class TestTestIntegrityGate(unittest.TestCase):
    def test_passes_on_real_repo(self) -> None:
        errors, stats = cti.check_repo(ROOT)
        self.assertEqual(errors, [], f"Real repo failed Gate 7b: {errors}")
        self.assertGreaterEqual(stats["python_test_files"], 14)
        self.assertGreaterEqual(stats["lean_test_and_proof_files"], 25)
        self.assertGreaterEqual(stats["golden_checks"], 400)

    def test_rejects_python_skips_tautologies_and_missing_asserts(self) -> None:
        cases = (
            (
                "skip_test",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        self.skipTest('missing')\n        self.assertEqual(1, len([]))\n",
                "banned silent skip",
            ),
            (
                "direct_skip_call",
                "from pytest import skip\ndef test_x(v):\n    skip('later')\n    assert v\n",
                "banned silent skip",
            ),
            (
                "skip_decorator",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    @unittest.skip('later')\n    def test_x(self):\n        self.assertTrue(bool(self))\n",
                "banned skip decorator",
            ),
            (
                "expected_failure_decorator",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    @unittest.expectedFailure\n    def test_x(self):\n        self.assertTrue(bool(self))\n",
                "banned skip decorator",
            ),
            (
                "raise_skip_test",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        raise unittest.SkipTest('later')\n        self.assertTrue(bool(self))\n",
                "raise SkipTest",
            ),
            (
                "swallow_assertion_error",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        try:\n            self.assertEqual(self.id(), 'x')\n        except AssertionError:\n            pass\n",
                "AssertionError",
            ),
            (
                "swallow_exception",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        try:\n            self.assertEqual(self.id(), 'x')\n        except Exception:\n            pass\n",
                "Exception",
            ),
            (
                "assert_true_const",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        self.assertTrue(True or False)\n",
                "tautological constant",
            ),
            (
                "assert_true_kw_const",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        self.assertTrue(expr=1 == 1)\n",
                "tautological constant",
            ),
            (
                "assert_true_self_cmp",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        val = self.id()\n        self.assertTrue(val == val)\n",
                "tautological self-comparison",
            ),
            (
                "assert_equal_kw_self",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        val = self.id()\n        self.assertEqual(first=val, second=val)\n",
                "tautological self-comparison",
            ),
            (
                "assert_equal_consts",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        self.assertEqual(len('abc' * 4), 12)\n",
                "tautological constant comparison",
            ),
            (
                "bare_const_assert",
                "def test_x():\n    assert True or False\n",
                "tautological constant assert",
            ),
            (
                "bare_self_assert",
                "def test_x(v):\n    assert v == v\n",
                "tautological self-comparison assert",
            ),
            (
                "no_assertions",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_empty(self):\n        x = 1 + 1\n",
                "has no assertions",
            ),
            (
                "uncalled_nested_assert",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_nested(self):\n        def inner():\n            self.assertEqual(self.id(), 'x')\n        return None\n",
                "has no assertions",
            ),
            (
                "shadowed_noop_assert_helper",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def assert_noop(self, x):\n        pass\n"
                "    def test_noop(self):\n        self.assert_noop(self.id())\n",
                "has no assertions",
            ),
            (
                "duplicate_test_method",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_dup(self):\n        self.assertTrue(bool(self))\n"
                "    def test_dup(self):\n        self.assertTrue(bool(self))\n",
                "duplicate test",
            ),
            (
                "bare_comparison_stmt",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_bare(self):\n        self.id() == 'x'\n        self.assertTrue(bool(self))\n",
                "bare comparison",
            ),
            (
                "uncalled_mock_assert",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_mock(self):\n        m = object()\n        m.assert_called_once\n        self.assertTrue(bool(self))\n",
                "uncalled mock assertion",
            ),
            (
                "vacuous_len_ge_zero",
                "def test_len(xs):\n    assert len(xs) >= 0\n",
                "len(...) >= 0",
            ),
            (
                "vacuous_empty_str_in",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_in(self):\n        self.assertIn('', self.id())\n",
                "empty-string",
            ),
            (
                "complementary_or_assert",
                "def test_or(a, b):\n    assert a == b or a != b\n",
                "complementary",
            ),
            (
                "unreachable_after_return",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_ret(self):\n        return\n        self.assertTrue(bool(self))\n",
                "unreachable statement",
            ),
            (
                "conditional_only_assert",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def test_cond(self):\n        if self.id():\n            self.assertTrue(bool(self))\n",
                "unguarded conditional/loop",
            ),
            (
                "vacuous_dynamic_loop_assert",
                "def test_loop(items):\n    for x in items:\n        assert x > 0\n",
                "unguarded conditional/loop",
            ),
            (
                "reassigned_empty_list_loop",
                "def test_reassigned():\n    xs = [1]\n    xs = []\n    for x in xs:\n        assert x > 0\n",
                "unguarded conditional/loop",
            ),
            (
                "early_return_before_assert",
                "def test_early(cond, x):\n    if cond:\n        return\n    assert x > 0\n",
                "unguarded conditional/loop",
            ),
            (
                "try_except_swallowed_assert",
                "def test_try(x):\n    try:\n        int(x)\n        assert x == '1'\n    except ValueError:\n        pass\n",
                "unguarded conditional/loop",
            ),
            (
                "conditional_helper_indirection",
                "import unittest\nclass T(unittest.TestCase):\n"
                "    def _maybe(self, cond):\n        if cond:\n            self.assertTrue(bool(self))\n"
                "    def test_h(self):\n        self._maybe(bool(self))\n",
                "unguarded conditional/loop",
            ),
            (
                "starred_empty_loop",
                "def test_star(empty):\n    for x in [*empty]:\n        assert x > 0\n",
                "unguarded conditional/loop",
            ),
            (
                "unreachable_after_break",
                "def test_brk():\n    for x in [1]:\n        break\n        assert x > 0\n",
                "unreachable statement",
            ),
            (
                "duplicate_test_class",
                "import unittest\nclass TestDup(unittest.TestCase):\n    def test_a(self):\n        self.assertTrue(bool(self))\n"
                "class TestDup(unittest.TestCase):\n    def test_b(self):\n        self.assertTrue(bool(self))\n",
                "duplicate test class",
            ),
        )
        for label, src, needle in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                tfile = root / "scripts" / "tests" / "test_probe.py"
                tfile.parent.mkdir(parents=True)
                tfile.write_text(src, encoding="utf-8")
                errors, _ = cti.check_python_tests(root)
                self.assertTrue(any(needle in e for e in errors), f"{label}: {errors}")

    def test_allows_helper_delegating_assertions_and_ignores_strings(self) -> None:
        src = (
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def _check(self, got, want):\n"
            "        self.assertEqual(got, want)\n"
            "    def test_via_helper(self):\n"
            "        msg = 'self.skipTest(1) self.assertTrue(True)'\n"
            "        self._check(len(msg), 38)\n"
            "        self.assertFalse('' in [msg])\n"
            "        with self.assertRaises(TypeError):\n"
            "            msg < 1\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tfile = root / "scripts" / "tests" / "test_clean.py"
            tfile.parent.mkdir(parents=True)
            tfile.write_text(src, encoding="utf-8")
            errors, n_files = cti.check_python_tests(root)
            self.assertEqual(errors, [], errors)
            self.assertEqual(n_files, 1)

    def test_rejects_lean_tautologies_including_forall_cons_attr_and_eq_compiler(self) -> None:
        cases = (
            ("Tests/BadTrue.lean", "theorem t_ok : True := trivial\n", "proves True/trivial"),
            ("Tests/BadAnon.lean", "example : True := by\n  trivial\n", "proves True/trivial"),
            ("Tests/BadAttr.lean", "@[simp] theorem t_attr : True := trivial\n", "proves True/trivial"),
            ("Tests/BadMatch.lean", "theorem t_match : Nat -> True\n  | _ => trivial\n", "proves True/trivial"),
            ("CampCite/CTR13/Proofs/BadSelf.lean", "theorem self_eq (x : Nat) : x = x := rfl\n", "self-equality"),
            ("CampCite/CTR13/Proofs/BadForall.lean", "theorem bad_fa : ∀ x : Nat, x = x := fun _ => rfl\n", "self-equality"),
            ("CampCite/CTR13/Proofs/BadCons.lean", "theorem bad_cons (x : Nat) (xs : List Nat) : x :: xs = x :: xs := rfl\n", "self-equality"),
            ("CampCite/CTR13/Proofs/BadQuote.lean", "theorem self_quote (c : Char) : (c == '\"') = (c == '\"') := rfl\n", "self-equality"),
            ("Tests/BadAssert.lean", 'def run : IO Unit := do\n  assertTrue "always" true\n', "assertTrue ... true"),
        )
        for rel, src, needle in cases:
            with self.subTest(file=rel), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                p = root / rel
                p.parent.mkdir(parents=True)
                p.write_text(src, encoding="utf-8")
                errors, _ = cti.check_lean_tests_and_proofs(root)
                self.assertTrue(any(needle in e for e in errors), f"{rel}: {errors}")

    def test_allows_distinct_strings_cons_primed_ids_and_subgoal_trivial_in_lean(self) -> None:
        src = (
            "-- theorem fake : True := trivial\n"
            "/- theorem nested : x = x := rfl -/\n"
            'def note : String := "assertTrue \\"x\\" true"\n'
            'theorem distinct_strings : norm "abc" = norm "ABC" := rfl\n'
            "theorem cons_non_taut (x : Nat) (xs : List Nat) : f x :: xs = xs := by sorry\n"
            "theorem primed_quote (f' : Char -> Nat) : f' '\"' = 1 := rfl\n"
            "theorem helper_uses_trivial (xs : List Nat) : xs.length >= 0 := by\n"
            "  have _ : True := trivial\n"
            "  exact Nat.zero_le _\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / "Tests" / "Clean.lean"
            p.parent.mkdir(parents=True)
            p.write_text(src, encoding="utf-8")
            errors, n_files = cti.check_lean_tests_and_proofs(root)
            self.assertEqual(errors, [], errors)
            self.assertEqual(n_files, 1)

    def test_rejects_empty_and_malformed_golden_vectors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Tests").mkdir()
            (root / "Tests" / "CoreGoldenVectors.json").write_text(
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "vectors": [
                            {
                                "name": "vacuous_vec",
                                "category": "books",
                                "input": {"schemaVersion": 1, "records": [], "clusters": []},
                                "expectedVerdict": "ready",
                                "expectedClusters": [],
                                "expectedBibliography": [],
                                "expectedDiagnosticCodes": [],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            (root / "Tests" / "APAGoldenVectors.json").write_text("[]\n", encoding="utf-8")
            (root / "Tests" / "CrossStyleSyntheticBank.json").write_text(
                json.dumps(
                    {
                        "schemaVersion": 1,
                        "cards": [
                            {
                                "id": "vacuous_card",
                                "styles": {
                                    "apa7": {"section": "10.2", "bibSubstrings": [""]},
                                    "harvard_au": {"unsupported": True, "reason": "n/a"},
                                },
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errors, _ = cti.check_golden_vectors(root)
            joined = "\n".join(errors)
            self.assertIn("vacuous_vec", joined)
            self.assertIn("vacuous_card", joined)
            self.assertIn("APAGoldenVectors.json", joined)


if __name__ == "__main__":
    unittest.main()
