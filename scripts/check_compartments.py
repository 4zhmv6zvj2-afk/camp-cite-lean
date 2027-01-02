#!/usr/bin/env python3
"""Enforce the compartment DAG (Core, CTR13/APA7/HarvardAU/IEEE siblings, Export, CLI), zero Lean.* imports, allowlisted Std, zero orphans, zero external deps, and no *_Examples*.lean modules."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.'`]+)", re.MULTILINE)
REQUIRE_RE = re.compile(r"^\s*\[\[require\]\]|\brequire\s+", re.MULTILINE)

# Stage 0: empty allowlist beyond Init; expand explicitly with maintainer review.
ALLOWED_STD_PREFIXES: tuple[str, ...] = ()

COMPARTMENT_ALLOWED: dict[str, tuple[str, ...]] = {
    "Core": ("CampCite.Core",),
    "CTR13": ("CampCite.Core", "CampCite.CTR13"),
    "APA7": ("CampCite.Core", "CampCite.APA7"),
    "HarvardAU": ("CampCite.Core", "CampCite.HarvardAU"),
    "IEEE": ("CampCite.Core", "CampCite.IEEE"),
    "Export": ("CampCite.Core", "CampCite.CTR13", "CampCite.APA7", "CampCite.HarvardAU", "CampCite.IEEE", "CampCite.Export"),
    "CLI": ("CampCite.Core", "CampCite.CTR13", "CampCite.APA7", "CampCite.HarvardAU", "CampCite.IEEE", "CampCite.Export", "CampCite.CLI"),
}


def strip_comments(source: str) -> str:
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


def module_name_for(path: Path, root: Path) -> str:
    rel = path.relative_to(root).with_suffix("")
    return ".".join(rel.parts)


def compartment_of(mod_name: str) -> str | None:
    if mod_name == "CampCite":
        return "ROOT"
    for comp in ("Core", "CTR13", "APA7", "HarvardAU", "IEEE", "Export", "CLI"):
        prefix = f"CampCite.{comp}"
        if mod_name == prefix or mod_name.startswith(prefix + "."):
            return comp
    return None


def matches_prefix(name: str, prefixes: tuple[str, ...]) -> bool:
    return any(name == p or name.startswith(p + ".") for p in prefixes)


def is_init_or_allowed_std(mod_name: str) -> bool:
    if mod_name == "Init" or mod_name.startswith("Init."):
        return True
    return matches_prefix(mod_name, ALLOWED_STD_PREFIXES)


def parse_imports(path: Path) -> list[str]:
    clean = strip_comments(path.read_text(encoding="utf-8"))
    return [m.group(1) for m in IMPORT_RE.finditer(clean)]


def check_lakefile(root: Path) -> list[str]:
    lakefile = root / "lakefile.toml"
    if not lakefile.exists():
        return ["lakefile.toml is missing"]
    text = lakefile.read_text(encoding="utf-8")
    # Ignore TOML comments.
    code_lines = [line.split("#", 1)[0] for line in text.splitlines()]
    code = "\n".join(code_lines)
    errors: list[str] = []
    if REQUIRE_RE.search(code):
        errors.append(
            "lakefile.toml declares an external dependency ('require'); "
            "Stages 0-3 require zero external Lake packages."
        )
    if "autoImplicit = false" not in code:
        errors.append("lakefile.toml must set 'autoImplicit = false' under [leanOptions].")
    if "relaxedAutoImplicit = false" not in code:
        errors.append("lakefile.toml must set 'relaxedAutoImplicit = false' under [leanOptions].")
    if "warningAsError = true" not in code:
        errors.append("lakefile.toml must set 'warningAsError = true' under [leanOptions].")
    return errors


def check_repo(root: Path) -> tuple[list[str], int]:
    errors = check_lakefile(root)
    camp_root = root / "CampCite.lean"
    camp_dir = root / "CampCite"
    lean_files: list[Path] = []
    if camp_root.exists():
        lean_files.append(camp_root)
    if camp_dir.is_dir():
        lean_files.extend(sorted(camp_dir.rglob("*.lean")))

    if not lean_files:
        return ["no CampCite Lean files found"], 0

    graph: dict[str, list[str]] = {}
    for path in lean_files:
        rel = path.relative_to(root).as_posix()
        mod = module_name_for(path, root)
        if path != camp_root and "_examples" in path.stem.lower():
            errors.append(
                f"{rel}: worked-example Lean module '{mod}' is forbidden; add synthetic end-to-end "
                "JSON golden CLI vectors under Tests/ and bind them in contracts/*-traceability.json "
                "instead (reserve CampCite/*/Proofs/ for universal invariants)."
            )
        imports = parse_imports(path)
        graph[mod] = imports
        comp = compartment_of(mod)
        if comp is None:
            errors.append(
                f"{rel}: module '{mod}' is outside the "
                "compartment layout (Core, CTR13, APA7, HarvardAU, IEEE, Export, CLI)."
            )
            continue
        for imp in imports:
            if imp == "Lean" or imp.startswith("Lean."):
                errors.append(
                    f"{mod}: forbidden import '{imp}' (zero Lean.* imports allowed in CampCite/)."
                )
            elif comp == "ROOT":
                if not (imp.startswith("CampCite.") or is_init_or_allowed_std(imp)):
                    errors.append(f"{mod}: unexpected root import '{imp}'.")
            else:
                allowed = COMPARTMENT_ALLOWED[comp]
                if matches_prefix(imp, allowed) or is_init_or_allowed_std(imp):
                    continue
                if imp.startswith("CampCite."):
                    errors.append(
                        f"{mod} ({comp}): forbidden upward/cross-compartment import '{imp}' "
                        f"(allowed CampCite prefixes: {', '.join(allowed)})."
                    )
                else:
                    errors.append(
                        f"{mod} ({comp}): non-allowlisted external/Std import '{imp}' "
                        "(only Init and allowlisted pure Std.Data.* are permitted)."
                    )

    # Check zero orphan files under CampCite/ (every module reachable from CampCite).
    if "CampCite" in graph:
        reachable: set[str] = set()
        stack = ["CampCite"]
        while stack:
            cur = stack.pop()
            if cur in reachable:
                continue
            reachable.add(cur)
            for imp in graph.get(cur, []):
                if imp in graph and imp not in reachable:
                    stack.append(imp)
        for mod in sorted(graph):
            if mod not in reachable:
                errors.append(
                    f"orphan module '{mod}' is not transitively imported by CampCite.lean "
                    "(import it or remove the dead file)."
                )
    else:
        errors.append("CampCite.lean root module is missing.")

    return errors, len(lean_files)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args(argv)
    errors, count = check_repo(args.root.resolve())
    if errors:
        print(f"check_compartments: FAIL ({len(errors)} violation(s))")
        for err in errors:
            print(f"  - {err}")
        print(
            "Fix: keep imports strictly one-way (CLI -> Export -> {CTR13, APA7, HarvardAU, IEEE} -> Core, "
            "zero cross-imports between CTR13, APA7, HarvardAU, and IEEE), "
            "avoid Lean.* and unapproved Std.* imports, avoid *_Examples*.lean modules under CampCite/, "
            "and import every CampCite/ file from CampCite.lean."
        )
        return 1
    print(
        f"check_compartments: PASS ({count} CampCite modules, 4-sibling compartment DAG intact, "
        "0 orphans, 0 external deps)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
