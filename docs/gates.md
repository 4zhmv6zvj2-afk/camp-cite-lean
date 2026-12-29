# Deterministic gates

Run every gate with one command (requires Python 3.12+; `.githooks/pre-push` resolves a Python 3.12+ interpreter or falls back to `uv run --no-project python`):

```sh
python3 scripts/run_gates.py
```

Every gate prints **what broke** and **the exact fix rule or command** on failure. When all gates pass inside a git repository, `run_gates.py` writes an untracked `gate-stamp.json` (POSIX mode `0600`) inside `git rev-parse --git-dir` recording `commitSha`, UTC/epoch timestamps, `cleanTree`, Lean/Python versions, gate count, and the axiom audit summary.

## Active gates (Stages 0-3)

| # | Gate | Script / Command | What it enforces |
| :--- | :--- | :--- | :--- |
| 1 | Pre-build syntax | `scripts/check_prebuild_syntax.py` | Comment/string-aware Lean lexer run **before** `lake build`; bans `#eval`, `#run`, `set_option`, `macro`, `elab`, `command_elab`, `initialize`, `builtin_initialize`, `@[init]` inside `CampCite/`. |
| 2 | Build & tests | `lake build` + `lake test` + `lake exe smoke` | Compiles `CampCite`, `Tools`, `camp-cite-cli`, `audit-axioms`, `smoke`, and `wire_vectors` with `warningAsError = true` in `lakefile.toml` and runs `Tests/WireVectors.lean` and `Tests/Smoke.lean`. |
| 3 | Compiled Environment audit | `scripts/check_axioms.py` (`Tools/AuditAxioms.lean`) | Walks every compiled constant by module origin (public + `_private.*`) across `CampCite.*` and `Tests.*`; checks axiom allowlist (`propext`, `Quot.sound`, `Classical.choice`), banned escape hatches (`sorryAx`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable` in computational defs, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `native_decide`, `decide +native`, `bv_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `_native.native_decide.*`, `panic`/`dbgTrace`/`get!`), zero-IO in pure compartments (`CampCite.Core`, `CampCite.CTR13`, `CampCite.APA7`, `CampCite.HarvardAU`, `CampCite.Export`), transitive `Std.Data.*` purity, and zero orphan `.lean` files. |
| 4 | Compartments & deps | `scripts/check_compartments.py` | Enforces the 3-sibling compartment DAG (`CLI -> Export -> {CTR13, APA7, HarvardAU} -> Core`, zero `CTR13`/`APA7`/`HarvardAU` cross-imports), zero `Lean.*` imports in `CampCite/`, transitive allowlisted `Std.Data.*` only, zero external Lake deps, and zero orphan `.lean` files under `CampCite/`. |
| 5 | File sizes & LOC | `scripts/check_file_sizes.py` | Caps non-blank lines at `<= 400` (`.lean`) and `<= 350` (`.py`), plus a total tracked source LOC ceiling (`45000`, adjusted only with maintainer approval). |
| 6 | Hygiene & history | `scripts/check_hygiene.py` | Bans real home/volume paths, common secret patterns, literal `U+00B7` middle dots, non-RFC emails, and tracked or git-history `local-oracle/`, `local-references/`, or handbook PDF files. |
| 7 | Gate self-tests | `scripts/tests/` (`test_gates.py`, `test_traceability.py`, `test_apa7_traceability.py`, `test_core_golden_vectors.py`, `test_perf_bounds.py`, `test_release_gates.py`, `test_release_workflow.py`) | Runs negative fixtures and performance/throughput bounds (kept outside `CampCite/` and `Tests/`) proving Gates 1, 3, 4, 5, 6, 8, 9, 10, `tag_release.py`, CLI proof decoupling, O(N log N) perf bounds, and CI refusal of `run_local_oracle.py` actually reject violations. |
| 8 | Wire contract & CLI vectors | `scripts/check_wire_contract.py` + `scripts/check_core_golden_vectors.py` | Validates `contracts/ctr13-wire-schema.json`, `contracts/apa7-wire-schema.json`, `contracts/harvard-au-wire-schema.json`, `Tests/CoreGoldenVectors.json` (Gate 8b), and `Tests/APAGoldenVectors.json` (Gate 8c) against `camp-cite-cli`. |
| 9 | Traceability ledger parity | `scripts/check_traceability.py` + `scripts/check_apa7_traceability.py` | Verifies 1-to-1 parity between `contracts/ctr13-traceability.json` / `contracts/apa7-traceability.json`, `CTRSection` / `APASection` (`code`, `parse`, `isUnsupported`), and proof files (`--strict-freeze` enforces zero planned or unproved leaf entries). |
| 10 | Release version & gate stamp | `scripts/check_release_version.py` + `.git/gate-stamp.json` | Enforces `lakefile.toml` semver `version = "X.Y.Z"` parity with latest `## X.Y.Z - YYYY-MM-DD` heading in `CHANGELOG.md`, valid `schemaVersion` in `contracts/*.json`, optional `--tag vX.Y.Z` / `--verify-git-tag` (annotated tag on `HEAD` and `main` ancestry), and `--check-stamp` (fresh `<= 3600s`, POSIX mode `0600`, bound to `HEAD`, clean tree, and Lean/Python versions). |
