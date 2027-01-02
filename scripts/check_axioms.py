#!/usr/bin/env python3
"""Run Tools/AuditAxioms.lean on compiled CampCite and Tests environments."""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path


def run_audit(
    root: Path,
    modules: str = "CampCite,Tests.Smoke,Tests.WireVectors",
    check_prefixes: str = "CampCite,Tests",
    pure_prefixes: str = "CampCite.Core,CampCite.CTR13,CampCite.APA7,CampCite.HarvardAU,CampCite.IEEE,CampCite.Export",
    allow_std: str = "",
    verbose: bool = False,
) -> subprocess.CompletedProcess[str]:
    cmd = [
        "lake",
        "exe",
        "audit-axioms",
        "--modules",
        modules,
        "--check-prefixes",
        check_prefixes,
        "--pure-prefixes",
        pure_prefixes,
    ]
    if allow_std:
        cmd.extend(["--allow-std", allow_std])
    if verbose:
        cmd.append("--verbose")
    env = os.environ.copy()
    return subprocess.run(cmd, cwd=root, capture_output=True, text=True, env=env, check=False)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--modules", default="CampCite,Tests.Smoke,Tests.WireVectors")
    parser.add_argument("--check-prefixes", default="CampCite,Tests")
    parser.add_argument(
        "--pure-prefixes", default="CampCite.Core,CampCite.CTR13,CampCite.APA7,CampCite.HarvardAU,CampCite.IEEE,CampCite.Export"
    )
    parser.add_argument("--allow-std", default="")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args(argv)

    proc = run_audit(
        args.root.resolve(),
        modules=args.modules,
        check_prefixes=args.check_prefixes,
        pure_prefixes=args.pure_prefixes,
        allow_std=args.allow_std,
        verbose=args.verbose,
    )
    if proc.stdout:
        print(proc.stdout.rstrip())
    if proc.stderr:
        print(proc.stderr.rstrip(), file=sys.stderr)
    if proc.returncode != 0:
        print(
            "Fix: remove banned axioms/escape hatches (sorry, native_decide, opaque, partial, "
            "unsafe, noncomputable, extern, implemented_by, csimp, panic, IO in pure modules) "
            "and rebuild with 'lake build'.",
            file=sys.stderr,
        )
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
