#!/usr/bin/env python3
"""Local-only verbatim handbook oracle runner. Refuses CI; never echoes verbatim handbook text."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def is_ci_env(env: dict[str, str]) -> bool:
    for key in ("CI", "GITHUB_ACTIONS", "BUILDKITE", "GITLAB_CI", "CIRCLECI"):
        val = env.get(key, "").strip().lower()
        if val in {"1", "true", "yes"}:
            return True
    return False


def current_commit_sha(root: Path) -> str:
    proc = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout.strip() if proc.returncode == 0 else "unknown"


def normalize_quotes(text: str) -> str:
    return (
        text.replace("\u2018", "'")
        .replace("\u2019", "'")
        .replace("\u201c", '"')
        .replace("\u201d", '"')
    )


def run_oracle(root: Path, cases_path: Path, out_path: Path, cli_bin: Path) -> tuple[int, dict[str, object]]:
    if not cases_path.exists():
        raise FileNotFoundError(
            f"Local oracle cases file not found at {cases_path}. "
            "Keep verbatim cases strictly inside gitignored local-oracle/."
        )
    if not cli_bin.exists():
        raise FileNotFoundError(f"CLI binary not found at {cli_bin}. Run 'lake build' first.")

    data = json.loads(cases_path.read_text(encoding="utf-8"))
    edition = data.get("edition", "Cite Them Right (13th ed., 2025)")
    cases = data.get("cases", [])

    passed = 0
    failed_ids: list[dict[str, str]] = []
    section_counts: dict[str, list[int]] = {}
    digest = hashlib.sha256()

    for case in cases:
        cid = str(case["id"])
        sec = str(case["section"])
        section_counts.setdefault(sec, [0, 0])
        section_counts[sec][1] += 1

        raw_in = json.dumps(case["input"], ensure_ascii=False)
        proc = subprocess.run(
            [str(cli_bin)],
            input=raw_in,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        ok = True
        reason = ""
        if proc.returncode != 0:
            ok = False
            reason = f"cli_exit_{proc.returncode}"
        else:
            plan = json.loads(proc.stdout)
            exp_verdict = case.get("expectedVerdict", "ready")
            if plan.get("verdict") != exp_verdict:
                ok = False
                reason = f"verdict_mismatch:{plan.get('verdict')}!={exp_verdict}"
            if ok and "expectedBibliography" in case:
                actual_bib = {e["recordId"]: normalize_quotes(e["plain"]) for e in plan.get("bibliography", [])}
                exp_bib = {k: normalize_quotes(v) for k, v in case["expectedBibliography"].items()}
                if actual_bib != exp_bib:
                    ok = False
                    reason = "bibliography_mismatch"
            if ok and "expectedClusters" in case:
                actual_cl = {c["id"]: normalize_quotes(c["plain"]) for c in plan.get("renderedClusters", [])}
                exp_cl = {k: normalize_quotes(v) for k, v in case["expectedClusters"].items()}
                if actual_cl != exp_cl:
                    ok = False
                    reason = "cluster_mismatch"
            if ok and "expectedItalicRuns" in case:
                actual_italics = {
                    e["recordId"]: [r["text"] for r in e.get("runs", []) if r.get("style") == "italic"]
                    for e in plan.get("bibliography", [])
                }
                if actual_italics != case["expectedItalicRuns"]:
                    ok = False
                    reason = "italic_runs_mismatch"

        status = "PASS" if ok else "FAIL"
        digest.update(f"{cid}|{sec}|{status}|{reason}\n".encode("utf-8"))
        if ok:
            passed += 1
            section_counts[sec][0] += 1
        else:
            # Redacted: never store or echo verbatim handbook strings.
            failed_ids.append({"id": cid, "section": sec, "reason": reason})

    total = len(cases)
    attestation: dict[str, object] = {
        "schemaVersion": 1,
        "commitSha": current_commit_sha(root),
        "generatedAtUtc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "edition": edition,
        "totalCases": total,
        "passedCases": passed,
        "failedCases": total - passed,
        "passRate": f"{(100.0 * passed / total):.1f}%" if total else "0.0%",
        "sectionsCovered": {sec: {"passed": p, "total": t} for sec, (p, t) in sorted(section_counts.items())},
        "failedCaseIds": failed_ids,
        "summarySha256": digest.hexdigest(),
        "redactionNotice": "Contains IDs, section counts, and digest only; zero verbatim handbook prose or examples.",
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(attestation, indent=2) + "\n", encoding="utf-8")
    return (0 if passed == total and total > 0 else 1), attestation


def main(argv: list[str] | None = None) -> int:
    if is_ci_env(os.environ):
        print(
            "run_local_oracle: REFUSED — local verbatim handbook oracle must never run in CI.",
            file=sys.stderr,
        )
        return 2

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--cases", type=Path, default=None)
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--cli", type=Path, default=None)
    args = parser.parse_args(argv)

    root = args.root.resolve()
    cases_path = args.cases or (root / "local-oracle" / "cases.json")
    out_path = args.out or (root / "local-oracle" / "attestation.json")
    cli_bin = args.cli or (root / ".lake" / "build" / "bin" / "camp-cite-cli")

    try:
        rc, att = run_oracle(root, cases_path, out_path, cli_bin)
    except FileNotFoundError as exc:
        print(f"run_local_oracle: ERROR — {exc}", file=sys.stderr)
        return 2

    print("=== Local Verbatim Handbook Oracle Summary (Redacted) ===")
    print(f"- Edition: {att['edition']}")
    print(f"- Commit: {att['commitSha']}")
    print(f"- Result: {att['passedCases']}/{att['totalCases']} passed ({att['passRate']})")
    print(f"- Sections: {', '.join(sorted(att['sectionsCovered'].keys()))}")
    print(f"- Summary SHA-256: {att['summarySha256']}")
    try:
        display_out = out_path.resolve().relative_to(root).as_posix()
    except ValueError:
        display_out = out_path.as_posix()
    print(f"- Attestation written to: {display_out} (gitignored)")
    if att["failedCaseIds"]:
        print("- Failed case IDs (redacted):")
        for f in att["failedCaseIds"]:
            print(f"  - {f['id']} ({f['section']}): {f['reason']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
