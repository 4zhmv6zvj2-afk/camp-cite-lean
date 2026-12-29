#!/usr/bin/env python3
"""Single-command gate runner with self-explaining failures, gate stamp, and plain-English summary."""

from __future__ import annotations

import datetime as dt
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MIN_PYTHON = (3, 12)


def check_python_version(version_info: tuple[int, ...] = sys.version_info[:3]) -> tuple[bool, str]:
    if tuple(version_info[:2]) < MIN_PYTHON:
        found = ".".join(str(part) for part in version_info[:3])
        return False, (
            f"run_gates: FAIL — requires Python {MIN_PYTHON[0]}.{MIN_PYTHON[1]}+ (running {found}).\n"
            "Fix: put Python 3.12+ on PATH (e.g. /opt/homebrew/bin/python3) "
            "or run via `uv run --no-project python scripts/run_gates.py`."
        )
    return True, ""


def _with_elan_path(env: dict[str, str]) -> dict[str, str]:
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = env.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return env


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def _resolve_git_dir(root: Path) -> Path | None:
    proc = _git(root, "rev-parse", "--git-dir")
    if proc.returncode != 0:
        return None
    raw = proc.stdout.strip()
    if not raw:
        return None
    p = Path(raw)
    return p.resolve() if p.is_absolute() else (root / p).resolve()


def _detect_lean_version(root: Path, env: dict[str, str]) -> str | None:
    try:
        proc = subprocess.run(
            ["lean", "--version"],
            cwd=root,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    for line in proc.stdout.splitlines():
        text = line.strip()
        if text:
            return text
    return None


def write_gate_stamp(
    root: Path,
    gates_passed: int,
    audit_summary: str,
    env: dict[str, str] | None = None,
) -> Path | None:
    git_dir = _resolve_git_dir(root)
    if git_dir is None or not git_dir.is_dir():
        return None
    head_proc = _git(root, "rev-parse", "HEAD")
    if head_proc.returncode != 0 or not head_proc.stdout.strip():
        return None
    status_proc = _git(root, "status", "--porcelain")
    clean_tree = status_proc.returncode == 0 and not status_proc.stdout.strip()
    run_env = _with_elan_path(os.environ.copy()) if env is None else env
    lean_version = _detect_lean_version(root, run_env)
    if lean_version is None:
        raise RuntimeError(
            "cannot determine Lean version via 'lean --version'; refusing to write gate-stamp.json."
        )
    now_dt = dt.datetime.now(dt.timezone.utc)
    payload = {
        "schemaVersion": 1,
        "commitSha": head_proc.stdout.strip(),
        "generatedAtEpoch": int(now_dt.timestamp()),
        "generatedAtUtc": now_dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "cleanTree": clean_tree,
        "leanVersion": lean_version,
        "pythonVersion": platform.python_version(),
        "gatesPassed": gates_passed,
        "auditSummary": audit_summary,
    }
    stamp_path = git_dir / "gate-stamp.json"
    encoded = (json.dumps(payload, indent=2) + "\n").encode("utf-8")
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC
    fd = os.open(stamp_path, flags, 0o600)
    try:
        os.write(fd, encoded)
    finally:
        os.close(fd)
    if os.name == "posix":
        os.chmod(stamp_path, 0o600)
    return stamp_path


def run_step(label: str, cmd: list[str], fix_hint: str, env: dict[str, str]) -> tuple[bool, float, str]:
    t0 = time.monotonic()
    print(f"\n==> {label}")
    proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, check=False)
    elapsed = time.monotonic() - t0
    output = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
    if output:
        print(output)
    if proc.returncode != 0:
        print(f"FAIL [{elapsed:.2f}s]: {label}")
        print(f"Fix: {fix_hint}")
        return False, elapsed, output
    print(f"PASS [{elapsed:.2f}s]: {label}")
    return True, elapsed, output


def _extract_line(
    results: list[tuple[str, bool, float, str]],
    label_prefix: str,
    line_prefix: str,
    fallback: str,
) -> str:
    for label, _, _, output in results:
        if not label.startswith(label_prefix):
            continue
        for line in output.splitlines():
            stripped = line.strip()
            if stripped.startswith(line_prefix):
                return stripped
    return fallback


def main() -> int:
    ok, msg = check_python_version()
    if not ok:
        print(msg)
        return 1
    env = _with_elan_path(os.environ.copy())
    py = sys.executable

    steps = [
        (
            "Gate 1: Pre-build syntax scan",
            [py, "scripts/check_prebuild_syntax.py"],
            "Remove banned compile-time directives (#eval, #run, set_option, elab, macro, initialize) from CampCite/.",
        ),
        (
            "Gate 2a: Lean build (warningAsError=true)",
            ["lake", "build"],
            "Fix Lean compiler errors or warnings reported above and re-run python3 scripts/run_gates.py.",
        ),
        (
            "Gate 2b: Lean wire vector & smoke tests",
            ["lake", "test"],
            "Inspect failing assertions in Tests/WireVectors.lean and re-run python3 scripts/run_gates.py.",
        ),
        (
            "Gate 2c: Lean smoke executable",
            ["lake", "exe", "smoke"],
            "Inspect failing assertions in Tests/Smoke.lean and re-run python3 scripts/run_gates.py.",
        ),
        (
            "Gate 3: Compiled Environment axiom & purity audit",
            [py, "scripts/check_axioms.py", "--verbose"],
            "Remove extra axioms, escape hatches (sorry/native_decide/partial/opaque/extern/csimp/panic), or pure-compartment IO.",
        ),
        (
            "Gate 4: Compartment DAG, deps & orphan check",
            [py, "scripts/check_compartments.py"],
            "Restore one-way imports (CLI -> Export -> {CTR13, APA7, HarvardAU} -> Core, zero CTR13/APA7/HarvardAU cross-imports), remove Lean.*/unapproved Std.* imports, and avoid orphans.",
        ),
        (
            "Gate 5: File sizes & LOC ceiling",
            [py, "scripts/check_file_sizes.py"],
            "Split oversized files by section/module rather than golfing; keep AGENTS.md <= 2 KB.",
        ),
        (
            "Gate 6: Hygiene & git history check",
            [py, "scripts/check_hygiene.py"],
            "Remove real home/volume paths, secrets, U+00B7 middle dots, non-RFC emails, or PDF/local-oracle files.",
        ),
        (
            "Gate 7: Negative gate self-tests",
            [py, "-m", "unittest", "discover", "-s", "scripts/tests", "-v"],
            "Inspect failing gate self-tests under scripts/tests/ and keep every ban enforced.",
        ),
        (
            "Gate 8: Wire contract schema & golden CLI vectors",
            [py, "scripts/check_wire_contract.py"],
            "Fix mismatches between CampCite/Export/WireCodec*.lean and contracts/*-wire-schema.json.",
        ),
        (
            "Gate 8b: Core golden CLI regression vectors",
            [py, "scripts/check_core_golden_vectors.py"],
            "Inspect failing vector(s) in Tests/CoreGoldenVectors.json and re-run python3 scripts/check_core_golden_vectors.py.",
        ),
        (
            "Gate 8c: APA 7th golden CLI regression vectors",
            [py, "scripts/check_core_golden_vectors.py", "--vectors", "Tests/APAGoldenVectors.json"],
            "Inspect failing vector(s) in Tests/APAGoldenVectors.json and re-run python3 scripts/check_core_golden_vectors.py --vectors Tests/APAGoldenVectors.json.",
        ),
        (
            "Gate 8d: Harvard AU golden CLI regression vectors",
            [py, "scripts/check_core_golden_vectors.py", "--vectors", "Tests/HarvardAUGoldenVectors.json"],
            "Inspect failing vector(s) in Tests/HarvardAUGoldenVectors.json and re-run python3 scripts/check_core_golden_vectors.py --vectors Tests/HarvardAUGoldenVectors.json.",
        ),
        (
            "Gate 9: CTR 13th traceability ledger parity",
            [py, "scripts/check_traceability.py"],
            "Align contracts/ctr13-traceability.json with CampCite/CTR13/Section.lean and CampCite/CTR13/Proofs/*.lean.",
        ),
        (
            "Gate 9b: APA 7th traceability ledger parity",
            [py, "scripts/check_apa7_traceability.py", "--strict-freeze"],
            "Align contracts/apa7-traceability.json with CampCite/APA7/Section.lean and CampCite/APA7/Proofs/*.lean.",
        ),
        (
            "Gate 9c: Harvard AU traceability ledger parity",
            [py, "scripts/check_harvard_au_traceability.py", "--strict-freeze"],
            "Align contracts/harvard-au-traceability.json with CampCite/HarvardAU/Section.lean and CampCite/HarvardAU/Proofs/*.lean.",
        ),
        (
            "Gate 10: Release version, changelog & contract parity",
            [py, "scripts/check_release_version.py"],
            "Align lakefile.toml version, CHANGELOG.md dated release heading, and contracts/*.json schemaVersion.",
        ),
    ]

    results: list[tuple[str, bool, float, str]] = []
    for label, cmd, hint in steps:
        ok, elapsed, output = run_step(label, cmd, hint, env)
        results.append((label, ok, elapsed, output))
        if not ok:
            print("\n=== Plain-English Summary ===")
            print(f"Stopped at: {label}")
            print("Status: BLOCKED — fix the issue above and re-run `python3 scripts/run_gates.py`.")
            return 1

    total_time = sum(t for _, _, t, _ in results)
    audit_line = _extract_line(results, "Gate 3:", "AuditAxioms:", "AuditAxioms passed")
    wire_line = _extract_line(results, "Gate 8:", "check_wire_contract:", "check_wire_contract passed")
    golden_line = _extract_line(
        results, "Gate 8b:", "check_core_golden_vectors", "check_core_golden_vectors passed"
    )
    apa_golden_line = _extract_line(
        results, "Gate 8c:", "check_core_golden_vectors", "APA golden vectors passed"
    )
    au_golden_line = _extract_line(
        results, "Gate 8d:", "check_core_golden_vectors", "Harvard AU golden vectors passed"
    )
    trace_line = _extract_line(results, "Gate 9:", "check_traceability:", "check_traceability passed")
    apa_trace_line = _extract_line(
        results, "Gate 9b:", "check_apa7_traceability:", "check_apa7_traceability passed"
    )
    au_trace_line = _extract_line(
        results, "Gate 9c:", "check_harvard_au_traceability:", "check_harvard_au_traceability passed"
    )
    release_line = _extract_line(results, "Gate 10:", "check_release_version:", "check_release_version passed")
    try:
        stamp_path = write_gate_stamp(ROOT, len(results), audit_line, env=env)
    except RuntimeError as exc:
        print("\n=== Plain-English Summary ===")
        print(f"FAIL: {exc}")
        print("Fix: Ensure 'lean --version' works on PATH (e.g. prepend ~/.elan/bin) and re-run python3 scripts/run_gates.py.")
        return 1

    print("\n=== Plain-English Proof Summary ===")
    print(f"- Overall status: ALL {len(results)}/{len(results)} gates passed in {total_time:.2f}s.")
    print(f"- Axiom & purity audit: {audit_line}")
    print(f"- Sections covered: {trace_line}")
    print(f"- APA 7th coverage: {apa_trace_line}")
    print(f"- Harvard AU coverage: {au_trace_line}")
    print(f"- Wire contract & CLI vectors: {wire_line}")
    print(f"- Core golden CLI vectors: {golden_line}")
    print(f"- APA 7th golden CLI vectors: {apa_golden_line}")
    print(f"- Harvard AU golden CLI vectors: {au_golden_line}")
    print(f"- Release metadata parity: {release_line}")
    if stamp_path is not None:
        print(f"- Untracked gate stamp written: {stamp_path.name} (mode 0600 inside git dir).")
    print("- Local verbatim handbook oracle: separate local human checkpoint (`python3 scripts/run_local_oracle.py`; refused in CI).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
