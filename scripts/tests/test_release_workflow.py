#!/usr/bin/env python3
"""Mutation-killing guard tests for release.yml and CLI proof-import decoupling."""

from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
RELEASE_YML = ROOT / ".github" / "workflows" / "release.yml"
CAMP_CITE_ROOT = ROOT / "CampCite.lean"
CLI_MAIN = ROOT / "CampCite" / "CLI" / "Main.lean"
WIRE_CODEC = ROOT / "CampCite" / "Export" / "WireCodec.lean"
WIRE_CODEC_APA7 = ROOT / "CampCite" / "Export" / "WireCodecAPA7.lean"
WIRE_CODEC_HARVARD_AU = ROOT / "CampCite" / "Export" / "WireCodecHarvardAU.lean"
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
            "build-windows",
            "publish-draft-release",
        }
        self.assertEqual(set(jobs), expected_jobs)
        self.assertEqual(_extract_needs(jobs["resolve-tag"]), [])
        for parallel_job in ("validate", "build-macos", "build-linux", "build-windows"):
            with self.subTest(job=parallel_job):
                self.assertEqual(_extract_needs(jobs[parallel_job]), ["resolve-tag"])
                self.assertEqual(_extract_contents_permission(jobs[parallel_job]), "read")
        self.assertEqual(_extract_contents_permission(jobs["resolve-tag"]), "read")
        self.assertIn("python3 scripts/check_prebuild_syntax.py", jobs["resolve-tag"])
        self.assertIn('rel.get("draft") is False', jobs["resolve-tag"])
        self.assertEqual(
            _extract_needs(jobs["publish-draft-release"]),
            ["resolve-tag", "validate", "build-macos", "build-linux", "build-windows"],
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

    def test_uploads_all_six_contract_json_assets(self) -> None:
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
        }
        self.assertTrue(expected_contracts.issubset(listed), f"missing: {sorted(expected_contracts - listed)}")
        for asset in sorted(expected_contracts):
            with self.subTest(asset=asset):
                self.assertTrue((ROOT / asset).is_file(), f"missing contract asset: {asset}")


class TestCliProofDecoupling(unittest.TestCase):
    def test_cli_and_wire_codec_do_not_import_umbrellas_or_proofs(self) -> None:
        wire_imports = _lean_imports(WIRE_CODEC)
        self.assertNotIn("CampCite.CTR13", wire_imports)
        self.assertNotIn("CampCite.APA7", wire_imports)
        for imp in wire_imports:
            self.assertNotIn(".Proofs", imp)
            self.assertNotEqual(imp, "CampCite.CTR13.Smoke")

        wire_apa7_imports = _lean_imports(WIRE_CODEC_APA7)
        self.assertNotIn("CampCite.APA7", wire_apa7_imports)
        self.assertNotIn("CampCite.CTR13", wire_apa7_imports)
        self.assertNotIn("CampCite.HarvardAU", wire_apa7_imports)
        for imp in wire_apa7_imports:
            self.assertNotIn(".Proofs", imp)

        wire_au_imports = _lean_imports(WIRE_CODEC_HARVARD_AU)
        self.assertNotIn("CampCite.HarvardAU", wire_au_imports)
        self.assertNotIn("CampCite.CTR13", wire_au_imports)
        self.assertNotIn("CampCite.APA7", wire_au_imports)
        for imp in wire_au_imports:
            self.assertNotIn(".Proofs", imp)

        wire_dispatch_imports = _lean_imports(WIRE_DISPATCH)
        self.assertNotIn("CampCite.CTR13", wire_dispatch_imports)
        self.assertNotIn("CampCite.APA7", wire_dispatch_imports)
        self.assertNotIn("CampCite.HarvardAU", wire_dispatch_imports)
        for imp in wire_dispatch_imports:
            self.assertNotIn(".Proofs", imp)

        cli_imports = _lean_imports(CLI_MAIN)
        self.assertNotIn("CampCite.Export", cli_imports)
        self.assertNotIn("CampCite.CTR13", cli_imports)
        self.assertNotIn("CampCite.APA7", cli_imports)
        self.assertNotIn("CampCite.HarvardAU", cli_imports)

        closure = _transitive_closure("CampCite.CLI.Main", ROOT)
        for mod in sorted(closure):
            self.assertNotIn(".Proofs.", mod)
            self.assertFalse(mod.endswith(".Proofs"))
            self.assertNotIn(mod, FORBIDDEN_CLI_MODULES)

    def test_root_umbrella_retains_all_compartments(self) -> None:
        root_imports = _lean_imports(CAMP_CITE_ROOT)
        self.assertEqual(
            root_imports,
            [
                "CampCite.Core",
                "CampCite.CTR13",
                "CampCite.APA7",
                "CampCite.HarvardAU",
                "CampCite.Export",
                "CampCite.CLI.Main",
            ],
        )


if __name__ == "__main__":
    unittest.main()
