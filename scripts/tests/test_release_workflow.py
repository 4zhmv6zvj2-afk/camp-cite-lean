#!/usr/bin/env python3
"""Mutation-killing guard tests for release.yml and CLI proof-import decoupling."""

from __future__ import annotations

import os
import re
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import run_gates  # noqa: E402

CI_YML = ROOT / ".github" / "workflows" / "ci.yml"
RELEASE_YML = ROOT / ".github" / "workflows" / "release.yml"
CAMP_CITE_ROOT = ROOT / "CampCite.lean"
CLI_DIR = ROOT / "CampCite" / "CLI"
WIRE_CODEC = ROOT / "CampCite" / "Export" / "WireCodec.lean"
WIRE_CODEC_APA7 = ROOT / "CampCite" / "Export" / "WireCodecAPA7.lean"
WIRE_CODEC_HARVARD_AU = ROOT / "CampCite" / "Export" / "WireCodecHarvardAU.lean"
WIRE_CODEC_IEEE = ROOT / "CampCite" / "Export" / "WireCodecIEEE.lean"
WIRE_DISPATCH = ROOT / "CampCite" / "Export" / "WireDispatch.lean"

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.'`]+)", re.MULTILINE)
USES_RE = re.compile(r"^\s*(?:-\s*)?uses:\s*([^\s#]+)", re.MULTILINE)
SHA_PIN_RE = re.compile(r"^[^@\s]+@[0-9a-f]{40}$")
STDIN_HEREDOC_COLLISION_RE = re.compile(r"\|\s*python3?(?:\.\d+)?\s+-\s*<<")
PWSH_HEREDOC_COLLISION_RE = re.compile(r"\|\s*pwsh\b.*<<")

FORBIDDEN_CLI_MODULES = (
    "CampCite.CTR13.Smoke",
    "CampCite.Export.JsonLeafProofs",
    "CampCite.Export.JsonProofs",
    "CampCite.Export.WireCoreProofs",
    "CampCite.Export.WireCoreItemProofs",
    "CampCite.Export.WireProofs",
    "CampCite.Export.WireAPA7Proofs",
    "CampCite.Export.WireHarvardAUProofs",
    "CampCite.Export.WireIEEEProofs",
    "CampCite.Export.WireNonInterference",
)


def _strip_lean_comments(source: str) -> str:
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _lean_imports(path: Path) -> list[str]:
    clean = _strip_lean_comments(path.read_text(encoding="utf-8"))
    return [m.group(1) for m in IMPORT_RE.finditer(clean)]


def _parse_workflow_jobs(text: str) -> dict[str, str]:
    lines = text.splitlines()
    jobs_start = None
    for idx, line in enumerate(lines):
        if line == "jobs:":
            jobs_start = idx + 1
            break
    if jobs_start is None:
        raise AssertionError("release.yml is missing top-level 'jobs:' block")

    jobs: dict[str, list[str]] = {}
    current: str | None = None
    for line in lines[jobs_start:]:
        if line and not line.startswith(" ") and not line.startswith("#"):
            break
        match = re.match(r"^  ([a-z][a-z0-9-]*):\s*$", line)
        if match:
            current = match.group(1)
            jobs[current] = []
        elif current is not None:
            jobs[current].append(line)
    return {name: "\n".join(body) for name, body in jobs.items()}


def _extract_needs(job_body: str) -> list[str]:
    inline = re.search(r"^    needs:\s*\[([^\]]*)\]\s*$", job_body, re.MULTILINE)
    if inline:
        return [item.strip() for item in inline.group(1).split(",") if item.strip()]
    scalar = re.search(r"^    needs:\s*([a-z][a-z0-9-]*)\s*$", job_body, re.MULTILINE)
    if scalar:
        return [scalar.group(1)]
    block = re.search(r"^    needs:\s*\n((?:      -\s*[a-z][a-z0-9-]*\s*\n?)+)", job_body, re.MULTILINE)
    if block:
        return re.findall(r"-\s*([a-z][a-z0-9-]*)", block.group(1))
    return []


def _extract_contents_permission(job_body: str) -> str | None:
    match = re.search(r"^    permissions:\s*\n      contents:\s*([a-z]+)\s*$", job_body, re.MULTILINE)
    return match.group(1) if match else None


def _transitive_closure(start_mod: str, root: Path) -> set[str]:
    graph: dict[str, list[str]] = {}
    for path in sorted((root / "CampCite").rglob("*.lean")):
        mod = ".".join(path.relative_to(root).with_suffix("").parts)
        graph[mod] = _lean_imports(path)
    visited: set[str] = set()
    stack = [start_mod]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        for imp in graph.get(cur, []):
            if imp in graph and imp not in visited:
                stack.append(imp)
    return visited


class TestReleaseWorkflow(unittest.TestCase):
    def test_parallel_job_graph_and_least_privilege(self) -> None:
        text = RELEASE_YML.read_text(encoding="utf-8")
        self.assertRegex(text, r"(?m)^permissions:\s*\{\s*\}\s*$")
        jobs = _parse_workflow_jobs(text)
        expected_jobs = {
            "resolve-tag",
            "validate",
            "build-macos",
            "build-linux",
            "build-linux-arm64",
            "build-windows",
            "publish-draft-release",
        }
        self.assertEqual(set(jobs), expected_jobs)
        self.assertEqual(_extract_needs(jobs["resolve-tag"]), [])
        for parallel_job in ("validate", "build-macos", "build-linux", "build-linux-arm64", "build-windows"):
            with self.subTest(job=parallel_job):
                self.assertEqual(_extract_needs(jobs[parallel_job]), ["resolve-tag"])
                self.assertEqual(_extract_contents_permission(jobs[parallel_job]), "read")
        self.assertEqual(_extract_contents_permission(jobs["resolve-tag"]), "read")
        self.assertIn("python3 scripts/check_prebuild_syntax.py", jobs["resolve-tag"])
        self.assertIn('rel.get("draft") is False', jobs["resolve-tag"])
        self.assertEqual(
            _extract_needs(jobs["publish-draft-release"]),
            ["resolve-tag", "validate", "build-macos", "build-linux", "build-linux-arm64", "build-windows"],
        )
        self.assertEqual(_extract_contents_permission(jobs["publish-draft-release"]), "write")
        publish = jobs["publish-draft-release"]
        self.assertNotIn('gh api -X POST "repos/${GITHUB_REPOSITORY}/releases"', publish)
        self.assertIn("if not drafts:", publish)
        patch_block = publish.split("gh api -X PATCH", 1)[1].split("> \"$rel_json_file\"", 1)[0]
        self.assertIn('-f tag_name="${RELEASE_TAG}"', patch_block)

    def test_no_slow_expand_archive_cache_or_stdin_heredoc_collisions(self) -> None:
        text = RELEASE_YML.read_text(encoding="utf-8")
        self.assertNotIn("Expand-Archive", text)
        self.assertNotIn("actions/cache", text)
        self.assertIsNone(STDIN_HEREDOC_COLLISION_RE.search(text))
        self.assertIsNone(PWSH_HEREDOC_COLLISION_RE.search(text))

        jobs = _parse_workflow_jobs(text)
        win = jobs["build-windows"]
        elan_hash_pos = win.find("if ($elanHash -ne $env:ELAN_WINDOWS_SHA256)")
        elan_tar_pos = win.find("tar -xf $elanZip -C $elanExtract")
        lean_hash_pos = win.find("if ($leanHash -ne $env:LEAN_WINDOWS_SHA256)")
        lean_tar_pos = win.find("tar -xf $leanZip -C $leanExtract")
        self.assertGreater(elan_hash_pos, 0)
        self.assertGreater(elan_tar_pos, elan_hash_pos)
        self.assertGreater(lean_hash_pos, elan_tar_pos)
        self.assertGreater(lean_tar_pos, lean_hash_pos)

    def test_all_actions_pinned_to_40_hex_sha(self) -> None:
        text = RELEASE_YML.read_text(encoding="utf-8")
        uses = USES_RE.findall(text)
        self.assertGreater(len(uses), 0)
        for ref in uses:
            with self.subTest(ref=ref):
                self.assertRegex(ref, SHA_PIN_RE)

    def test_uploads_all_eight_contract_json_assets(self) -> None:
        jobs = _parse_workflow_jobs(RELEASE_YML.read_text(encoding="utf-8"))
        publish = jobs["publish-draft-release"]
        match = re.search(r"assets=\(\s*(.*?)\s*\)", publish, re.DOTALL)
        self.assertIsNotNone(match, "publish-draft-release is missing assets=(...) block")
        listed = {line.strip() for line in match.group(1).splitlines() if line.strip()}
        expected_contracts = {
            "contracts/ctr13-wire-schema.json",
            "contracts/ctr13-traceability.json",
            "contracts/apa7-wire-schema.json",
            "contracts/apa7-traceability.json",
            "contracts/harvard-au-wire-schema.json",
            "contracts/harvard-au-traceability.json",
            "contracts/ieee-wire-schema.json",
            "contracts/ieee-traceability.json",
        }
        self.assertTrue(expected_contracts.issubset(listed), f"missing: {sorted(expected_contracts - listed)}")
        self.assertIn("release-staging/camp-cite-cli-linux-arm64", listed)
        self.assertIn("release-staging/SHA256SUMS-linux-arm64.txt", listed)
        for asset in sorted(expected_contracts):
            with self.subTest(asset=asset):
                self.assertTrue((ROOT / asset).is_file(), f"missing contract asset: {asset}")

    def test_ci_smoke_macos_skips_push_keeps_pr_and_dispatch(self) -> None:
        text = CI_YML.read_text(encoding="utf-8")
        jobs = _parse_workflow_jobs(text)
        for smoke_job in ("smoke-macos", "smoke-linux-arm64"):
            with self.subTest(job=smoke_job):
                smoke = jobs[smoke_job]
                if_match = re.search(r"^    if:\s*(.+)$", smoke, re.MULTILINE)
                self.assertIsNotNone(if_match, f"{smoke_job} is missing job-level if condition")
                cond = if_match.group(1).strip()
                self.assertIn("github.event_name != 'push'", cond)
                self.assertIn("needs.changes.outputs.docs_only != 'true'", cond)
                self.assertNotIn("github.event_name == 'pull_request'", cond)
        self.assertIn("name: Gates (ubuntu-24.04)", jobs["gates"])
        self.assertIn("fetch-depth: 0", jobs["gates"])
        self.assertIn("cancel-in-progress: true", text)

    def test_release_validate_reuses_axiom_output_without_second_run(self) -> None:
        jobs = _parse_workflow_jobs(RELEASE_YML.read_text(encoding="utf-8"))
        validate = jobs["validate"]
        self.assertIn("python3 scripts/run_gates.py --write-axiom-output", validate)
        self.assertIn('axiom_file="$RUNNER_TEMP/axiom-audit.txt"', validate)
        self.assertIn("test -f", validate)
        self.assertIn("test ! -L", validate)
        self.assertIn("test -s", validate)
        self.assertIn("AuditAxioms: PASS", validate)
        self.assertRegex(
            validate,
            r'(?m)^\s*axiom_digest=\$\(sha256sum "\$axiom_file" \| awk \'\{print \$1\}\'\)\s*$',
        )
        self.assertNotIn("check_axioms.py", validate)

    def test_release_build_windows_silences_progress_before_download(self) -> None:
        jobs = _parse_workflow_jobs(RELEASE_YML.read_text(encoding="utf-8"))
        win = jobs["build-windows"]
        pref_pos = win.find('$ProgressPreference = "SilentlyContinue"')
        dl_pos = win.find("Invoke-WebRequest")
        self.assertGreater(pref_pos, 0)
        self.assertGreater(dl_pos, pref_pos)

    def test_write_axiom_output_atomic_and_refuses_symlinks(self) -> None:
        sample = "AuditAxioms: PASS (synthetic)\nline two\n"
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            target = base / "nested" / "axiom-audit.txt"
            with mock.patch.object(run_gates.os, "replace", wraps=os.replace) as replace_spy:
                written = run_gates.write_axiom_output(target, sample)
            self.assertEqual(replace_spy.call_count, 1)
            src_tmp, dst_out = (Path(arg) for arg in replace_spy.call_args.args)
            self.assertNotEqual(src_tmp, target)
            self.assertEqual(src_tmp.parent, target.parent)
            self.assertEqual(dst_out, target)
            self.assertEqual(written.read_text(encoding="utf-8"), sample)
            if os.name == "posix":
                self.assertEqual(stat.S_IMODE(written.stat().st_mode), 0o600)
            self.assertEqual(sorted(p.name for p in target.parent.iterdir()), ["axiom-audit.txt"])
            with mock.patch.object(run_gates.os, "replace", side_effect=OSError("boom")):
                with self.assertRaises(OSError):
                    run_gates.write_axiom_output(target, "overwrite\n")
            self.assertEqual(target.read_text(encoding="utf-8"), sample)
            self.assertEqual(sorted(p.name for p in target.parent.iterdir()), ["axiom-audit.txt"])

            real_file = base / "real.txt"
            real_file.write_text("keep", encoding="utf-8")
            link_file = base / "link.txt"
            link_file.symlink_to(real_file)
            with self.assertRaises(ValueError):
                run_gates.write_axiom_output(link_file, sample)
            self.assertEqual(real_file.read_text(encoding="utf-8"), "keep")

            real_dir = base / "real-dir"
            real_dir.mkdir()
            link_dir = base / "link-dir"
            link_dir.symlink_to(real_dir)
            with self.assertRaises(ValueError):
                run_gates.write_axiom_output(link_dir / "axiom.txt", sample)
            self.assertEqual(list(real_dir.iterdir()), [])

            with self.assertRaises(ValueError):
                run_gates.write_axiom_output(real_dir, sample)
            with self.assertRaises(ValueError):
                run_gates.write_axiom_output(base / "nested" / ".." / "out.txt", sample)

            cli_proc = subprocess.run(
                [sys.executable, str(SCRIPTS / "run_gates.py"), "--write-axiom-output", str(link_file)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cli_proc.returncode, 1)
            self.assertIn("symlink", (cli_proc.stdout + cli_proc.stderr).lower())


def _forbidden_cli_closure_modules(closure: set[str]) -> list[str]:
    return [
        mod
        for mod in sorted(closure)
        if ".Proofs." in mod or mod.endswith(".Proofs") or mod.endswith("Proofs") or mod in FORBIDDEN_CLI_MODULES
    ]


class TestCliProofDecoupling(unittest.TestCase):
    def test_cli_and_wire_codec_do_not_import_umbrellas_or_proofs(self) -> None:
        style_umbrellas = ("CampCite.CTR13", "CampCite.APA7", "CampCite.HarvardAU", "CampCite.IEEE")
        for path in (WIRE_CODEC, WIRE_CODEC_APA7, WIRE_CODEC_HARVARD_AU, WIRE_CODEC_IEEE, WIRE_DISPATCH):
            imps = _lean_imports(path)
            for umb in style_umbrellas:
                self.assertNotIn(umb, imps)
            for imp in imps:
                self.assertNotIn(".Proofs", imp)
                self.assertFalse(imp.endswith("Proofs"))
                self.assertNotEqual(imp, "CampCite.CTR13.Smoke")
        cli_files = sorted(CLI_DIR.glob("*.lean"))
        expected_cli = {
            "Main.lean",
            "ByteBudget.lean",
            "BudgetCore.lean",
            "BudgetCTR13.lean",
            "BudgetAPA7.lean",
            "BudgetHarvardAU.lean",
            "BudgetIEEE.lean",
        }
        self.assertTrue(expected_cli.issubset({p.name for p in cli_files}))
        for path in cli_files:
            imps = _lean_imports(path)
            for umb in ("CampCite.Export", *style_umbrellas):
                self.assertNotIn(umb, imps)
            for imp in imps:
                self.assertNotIn(".Proofs", imp)
                self.assertFalse(imp.endswith("Proofs"))
        closure = _transitive_closure("CampCite.CLI.Main", ROOT)
        self.assertGreater(len(closure), 0)
        self.assertEqual(_forbidden_cli_closure_modules(closure), [])

    def test_forbidden_cli_closure_catches_wire_plan_proofs_mutation(self) -> None:
        clean = {"CampCite.CLI.Main", "CampCite.Export.WirePlan", "CampCite.Core.Document"}
        self.assertEqual(_forbidden_cli_closure_modules(clean), [])
        mutated = clean | {"CampCite.Export.WirePlanProofs"}
        self.assertEqual(_forbidden_cli_closure_modules(mutated), ["CampCite.Export.WirePlanProofs"])

    def test_root_umbrella_retains_all_compartments(self) -> None:
        root_imports = _lean_imports(CAMP_CITE_ROOT)
        self.assertEqual(
            root_imports,
            [
                "CampCite.Core",
                "CampCite.CTR13",
                "CampCite.APA7",
                "CampCite.HarvardAU",
                "CampCite.IEEE",
                "CampCite.Export",
                "CampCite.CLI.Main",
            ],
        )


if __name__ == "__main__":
    unittest.main()
