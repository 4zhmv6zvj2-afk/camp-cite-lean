#!/usr/bin/env python3
"""Negative gate self-tests kept outside CampCite/ and Tests/."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_compartments  # noqa: E402
import check_file_sizes  # noqa: E402
import check_hygiene  # noqa: E402
import check_prebuild_syntax  # noqa: E402


def _elan_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = env.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return env


class TestPrebuildSyntaxGate(unittest.TestCase):
    def test_ignores_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CampCite" / "Clean.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text(
                '-- #eval IO.println "ok"\n'
                '/- nested /- set_option autoImplicit true -/ #run pure () -/\n'
                'def msg : String := "native_decide initialize @[extern]"\n',
                encoding="utf-8",
            )
            self.assertEqual(check_prebuild_syntax.scan_file(lean, root), [])

    def test_rejects_banned_directives_and_tactics(self) -> None:
        cases = [
            ("#eval 1 + 1\n", "#eval"),
            ("#run IO.println \"x\"\n", "#run"),
            ("set_option autoImplicit true\n", "set_option"),
            ("initialize foo : Nat := 1\n", "initialize"),
            ("builtin_initialize bar : Nat := 1\n", "builtin_initialize"),
            ("macro \"foo\" : term => `(1)\n", "macro"),
            ("elab \"foo\" : term => failure\n", "elab"),
            ("@[init] def f : IO Unit := pure ()\n", "init"),
            ("@[implemented_by g] def f : Nat := 0\n", "implemented_by"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", "extern"),
            ("@[csimp] theorem t : 1 = 1 := rfl\n", "csimp"),
            ("theorem t : 1 = 1 := by native_decide\n", "native_decide"),
            ("theorem t : 1 = 1 := by decide +native\n", "decide +native"),
            ("theorem t : 1 = 1 := by bv_decide\n", "bv_decide"),
        ]
        for snippet, expected in cases:
            with self.subTest(expected=expected):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    lean = root / "CampCite" / "Bad.lean"
                    lean.parent.mkdir(parents=True)
                    lean.write_text(snippet, encoding="utf-8")
                    findings = check_prebuild_syntax.scan_file(lean, root)
                    self.assertTrue(findings, f"Expected violation for {expected!r}")
                    self.assertTrue(any(expected in f for f in findings), findings)


class TestCompartmentsGate(unittest.TestCase):
    def _write_min_repo(self, root: Path) -> None:
        (root / "lakefile.toml").write_text(
            "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nwarningAsError = true\n",
            encoding="utf-8",
        )
        (root / "CampCite.lean").write_text("import CampCite.Core\n", encoding="utf-8")
        core = root / "CampCite" / "Core.lean"
        core.parent.mkdir(parents=True, exist_ok=True)
        core.write_text("def x : Nat := 1\n", encoding="utf-8")

    def test_rejects_lean_import_and_upward_import_and_orphan(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write_min_repo(root)
            (root / "CampCite" / "Core" / "Bad.lean").parent.mkdir(parents=True)
            (root / "CampCite" / "Core" / "Bad.lean").write_text(
                "import Lean.Data.Json\nimport CampCite.CTR13\nimport Std.Sync\n",
                encoding="utf-8",
            )
            (root / "CampCite" / "Core.lean").write_text(
                "import CampCite.Core.Bad\n",
                encoding="utf-8",
            )
            (root / "CampCite" / "Core" / "Orphan.lean").write_text(
                "def orphan : Nat := 0\n",
                encoding="utf-8",
            )
            errors, _ = check_compartments.check_repo(root)
            joined = "\n".join(errors)
            self.assertIn("Lean.Data.Json", joined)
            self.assertIn("CampCite.CTR13", joined)
            self.assertIn("Std.Sync", joined)
            self.assertIn("orphan module 'CampCite.Core.Orphan'", joined)

    def test_rejects_external_require(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write_min_repo(root)
            (root / "lakefile.toml").write_text(
                "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
                "[[require]]\nname = \"mathlib\"\n",
                encoding="utf-8",
            )
            errors, _ = check_compartments.check_repo(root)
            self.assertTrue(any("external dependency" in e for e in errors), errors)

    def test_rejects_sibling_cross_imports_and_allows_three_sibling_dag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write_min_repo(root)
            (root / "CampCite.lean").write_text(
                "import CampCite.Core\nimport CampCite.CTR13\nimport CampCite.APA7\n"
                "import CampCite.HarvardAU\nimport CampCite.Export\nimport CampCite.CLI.Main\n",
                encoding="utf-8",
            )
            for rel, body in (
                ("CampCite/CTR13.lean", "import CampCite.Core\nimport CampCite.APA7\nimport CampCite.HarvardAU\n"),
                ("CampCite/APA7.lean", "import CampCite.Core\nimport CampCite.CTR13\nimport CampCite.HarvardAU\n"),
                ("CampCite/HarvardAU.lean", "import CampCite.Core\nimport CampCite.CTR13\nimport CampCite.APA7\n"),
                ("CampCite/Export.lean", "import CampCite.Core\nimport CampCite.CTR13\nimport CampCite.APA7\nimport CampCite.HarvardAU\n"),
                ("CampCite/CLI/Main.lean", "import CampCite.Core\nimport CampCite.APA7\nimport CampCite.HarvardAU\nimport CampCite.Export\n"),
            ):
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
            errors, _ = check_compartments.check_repo(root)
            joined = "\n".join(errors)
            self.assertIn("CampCite.CTR13 (CTR13): forbidden upward/cross-compartment import 'CampCite.APA7'", joined)
            self.assertIn("CampCite.CTR13 (CTR13): forbidden upward/cross-compartment import 'CampCite.HarvardAU'", joined)
            self.assertIn("CampCite.APA7 (APA7): forbidden upward/cross-compartment import 'CampCite.CTR13'", joined)
            self.assertIn("CampCite.APA7 (APA7): forbidden upward/cross-compartment import 'CampCite.HarvardAU'", joined)
            self.assertIn("CampCite.HarvardAU (HarvardAU): forbidden upward/cross-compartment import 'CampCite.CTR13'", joined)
            self.assertIn("CampCite.HarvardAU (HarvardAU): forbidden upward/cross-compartment import 'CampCite.APA7'", joined)
            self.assertNotIn("CampCite.Export", joined)
            self.assertNotIn("CampCite.CLI.Main", joined)
            for rel in ("CampCite/CTR13.lean", "CampCite/APA7.lean", "CampCite/HarvardAU.lean"):
                (root / rel).write_text("import CampCite.Core\n", encoding="utf-8")
            errors_ok, _ = check_compartments.check_repo(root)
            self.assertEqual(errors_ok, [], errors_ok)


class TestFileSizesGate(unittest.TestCase):
    def test_rejects_oversized_lean_py_and_agents(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Big.lean").write_text("\n".join("def a := 1" for _ in range(401)) + "\n", encoding="utf-8")
            (root / "big.py").write_text("\n".join("x = 1" for _ in range(351)) + "\n", encoding="utf-8")
            (root / "AGENTS.md").write_text("a" * 2049, encoding="utf-8")
            errors, _, _ = check_file_sizes.check_sizes(root, 400, 350, 10000)
            joined = "\n".join(errors)
            self.assertIn("Big.lean", joined)
            self.assertIn("big.py", joined)
            self.assertIn("AGENTS.md", joined)


class TestHygieneGate(unittest.TestCase):
    def test_rejects_paths_middle_dot_email_secret_and_pdf(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real_home = "/" + "Users" + "/" + "alice" + "/project"
            real_vol = "/" + "Volumes" + "/" + "ExternalDrive" + "/repo"
            bad_email = "person" + "@" + "gmail" + ".com"
            fake_tok = "ghp" + "_" + ("A" * 24)
            mdot = "\u00b7"
            (root / "bad.md").write_text(
                f"{real_home}\n{real_vol}\n{bad_email}\n{fake_tok}\nA {mdot} B\n",
                encoding="utf-8",
            )
            (root / "handbook.pdf").write_bytes(b"%PDF-1.4")
            errors, _ = check_hygiene.check_working_tree(root)
            joined = "\n".join(errors)
            self.assertIn("home path", joined)
            self.assertIn("volume path", joined)
            self.assertIn("non-RFC email", joined)
            self.assertIn("GitHub token", joined)
            self.assertIn("U+00B7", joined)
            self.assertIn("handbook.pdf", joined)

    def test_rejects_pdf_in_git_history(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "-C", str(root), "init", "-b", "main"], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True, capture_output=True)
            subprocess.run(
                ["git", "-C", str(root), "config", "user.email", "test@example.invalid"],
                check=True,
                capture_output=True,
            )
            pdf = root / "guide.pdf"
            pdf.write_bytes(b"%PDF-1.4")
            subprocess.run(["git", "-C", str(root), "add", "guide.pdf"], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(root), "commit", "-m", "add pdf"], check=True, capture_output=True)
            pdf.unlink()
            subprocess.run(["git", "-C", str(root), "rm", "guide.pdf"], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(root), "commit", "-m", "rm pdf"], check=True, capture_output=True)
            errors = check_hygiene.check_git_history(root)
            self.assertTrue(any("guide.pdf" in e for e in errors), errors)


class TestEnvironmentAuditGate(unittest.TestCase):
    def _audit_snippet(self, snippet: str, expected_substr: str) -> None:
        audit_bin = ROOT / ".lake" / "build" / "bin" / "audit-axioms"
        self.assertTrue(
            audit_bin.is_file(),
            f"audit-axioms binary missing at {audit_bin}; run 'lake build' first",
        )
        env = _elan_env()
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            src_dir = tdir / "CampCite" / "Core"
            src_dir.mkdir(parents=True)
            src_file = src_dir / "Probe.lean"
            olean_dir = tdir / "build" / "CampCite" / "Core"
            olean_dir.mkdir(parents=True)
            olean_file = olean_dir / "Probe.olean"
            src_file.write_text(snippet, encoding="utf-8")

            comp = subprocess.run(
                ["lean", f"--root={tdir}", "-o", str(olean_file), str(src_file)],
                cwd=tdir,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, f"probe failed to compile:\n{comp.stdout}\n{comp.stderr}")

            # Resolve base LEAN_PATH from lake env, prepend our temp build dir.
            lp = subprocess.run(
                ["lake", "env", "printenv", "LEAN_PATH"],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()
            audit_env = env.copy()
            audit_env["LEAN_PATH"] = f"{tdir / 'build'}{os.pathsep}{lp}"
            proc = subprocess.run(
                [str(audit_bin), "--modules", "CampCite.Core.Probe"],
                env=audit_env,
                capture_output=True,
                text=True,
                check=False,
            )
            combined = proc.stdout + "\n" + proc.stderr
            self.assertNotEqual(proc.returncode, 0, f"expected audit failure for {expected_substr!r}:\n{combined}")
            self.assertIn(expected_substr, combined, f"missing {expected_substr!r} in:\n{combined}")

    def test_rejects_private_sorry(self) -> None:
        self._audit_snippet(
            "private theorem hiddenSorry : 1 = 2 := by sorry\n",
            "sorryAx",
        )

    def test_rejects_public_sorry(self) -> None:
        self._audit_snippet(
            "theorem pubSorry : 1 = 2 := by sorry\n",
            "sorryAx",
        )

    def test_rejects_native_decide(self) -> None:
        self._audit_snippet(
            "theorem badNative : 1 + 1 = 2 := by native_decide\n",
            "native_decide",
        )

    def test_rejects_decide_plus_native(self) -> None:
        self._audit_snippet(
            "theorem badDecideNative : 1 + 1 = 2 := by decide +native\n",
            "_native.decide",
        )

    def test_rejects_partial_def(self) -> None:
        self._audit_snippet(
            "partial def loop (n : Nat) : Nat := loop (n + 1)\n",
            "opaque",
        )

    def test_rejects_opaque_def(self) -> None:
        self._audit_snippet(
            "opaque secret : Nat := 0\n",
            "opaque",
        )

    def test_rejects_implemented_by(self) -> None:
        self._audit_snippet(
            "def implFn (n : Nat) : Nat := n\n@[implemented_by implFn] def specFn (n : Nat) : Nat := n\n",
            "implemented_by",
        )

    def test_rejects_panic_bang(self) -> None:
        self._audit_snippet(
            "def boom : Nat := panic! \"bad\"\n",
            "panic",
        )

    def test_rejects_custom_axiom(self) -> None:
        self._audit_snippet(
            "axiom cheat : False\n",
            "axiom",
        )

    def test_rejects_pure_io(self) -> None:
        self._audit_snippet(
            "def badIO : IO Unit := pure ()\n",
            "IO",
        )

    def test_rejects_noncomputable(self) -> None:
        self._audit_snippet(
            "noncomputable def ncVal : Nat := Classical.choice ⟨0⟩\n",
            "noncomputable",
        )

    def test_rejects_extern(self) -> None:
        self._audit_snippet(
            "@[extern \"c_fake\"] def extVal (n : Nat) : Nat := n\n",
            "@[extern]",
        )

    def test_rejects_csimp(self) -> None:
        self._audit_snippet(
            "def f1 (n : Nat) : Nat := n + 0\n"
            "def f2 (n : Nat) : Nat := n\n"
            "@[csimp] theorem f1_eq_f2 : @f1 = @f2 := by funext n; simp [f1, f2]\n",
            "@[csimp]",
        )

    def test_rejects_spoofed_ctor_idx_impl(self) -> None:
        self._audit_snippet(
            "inductive Single | only\n"
            "unsafe def Single.ctorIdx._impl (_ : Single) : Nat := 0\n",
            "unsafe declaration",
        )


class TestStage1Gates(unittest.TestCase):
    def test_local_oracle_refuses_ci_env(self) -> None:
        env = os.environ.copy()
        env["CI"] = "true"
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS / "run_local_oracle.py")],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 2)
        self.assertIn("REFUSED", proc.stderr)

    def test_wire_contract_rejects_missing_schema(self) -> None:
        import check_wire_contract

        with tempfile.TemporaryDirectory() as tmp:
            errors, _, _ = check_wire_contract.validate_contract(Path(tmp))
            joined = "\n".join(errors)
            self.assertIn("contracts/ctr13-wire-schema.json is missing", joined)
            self.assertIn("contracts/apa7-wire-schema.json is missing", joined)
            self.assertIn("contracts/harvard-au-wire-schema.json is missing", joined)


if __name__ == "__main__":
    unittest.main()
