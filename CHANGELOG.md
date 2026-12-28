# Changelog

All notable changes to this project will be documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

## 0.1.0 - 2026-12-28

### Added

- **Stage 3 — Full `G1`–`G33` formalization & release hardening:**
  - Implemented and proved all 176 Section G leaf source types across `CampCite/CTR13/Sections/G01_Books.lean` through `G33_AI.lean`, with 24 finalized `explicitlyUnsupported` constructors proved to return `refused` diagnostics (`UNSUPPORTED_SECTION`) rather than silently falling back.
  - Machine-checked 5,578 compiled Lean 4 theorems (429 source-level `theorem` declarations) across 109 modules (`Totality`, `SortOrder`, `Disambiguation`, `Invariants`, `G01_Examples`–`G33_Examples`, `WireProofs`, `WireNonInterference`) within `{propext, Quot.sound, Classical.choice}` and zero escape hatches.
  - Verified 231/231 pass on the separate local maintainer verbatim handbook oracle (`local-oracle/`, gitignored and refused in CI).
  - Added `THREAT-MODEL.md` documenting principals, assets, trust boundaries, bounded JSON wire limits, Lean TCB & Link 1/Link 2 honesty, supply-chain hash-pinning, copyright/IP hygiene, and private-to-public handoff.
  - Added Gate 10 (`scripts/check_release_version.py`), untracked `0600` `.git/gate-stamp.json` generation in `scripts/run_gates.py`, annotated-tag release helper (`scripts/tag_release.py`), negative release gate tests (`scripts/tests/test_release_gates.py`), and manual 3-platform hash-pinned draft release workflow (`.github/workflows/release.yml` for Apple Silicon macOS `arm64`, Linux `x64`, and Windows `x64`).
- **Stage 2 — Full traceability audit & interface freeze:**
  - Completed full Sections E, F, and `G1`–`G33` traceability ledger (`contracts/ctr13-traceability.json`) with 200 frozen nested `CTRSection` constructors (176 implemented leaves + 24 `explicitlyUnsupported`), Gate 9 (`scripts/check_traceability.py` including `--strict-freeze`), and complete bounded wire JSON round-trip proofs (`JsonLeafProofs`, `JsonProofs`, `WireCoreProofs`, `WireProofs`).
- **Stage 1 — Vertical slice:**
  - Pure `CampCite.Core` data model (`CleanText`, `StyledText`, `NormalizedUrl`, `WorkTitle`/`ContainerTitle`, `Contributor`, `PartialDate`/`DateStatus`, algebraic `Locator`, `DocumentPlan`), `CampCite.CTR13` kernel (`planDocument`, Sections E & F core, `G1.1`–`G1.16` Books, `G2.1`–`G2.2` Journals), total bounded `CampCite.Export` JSON codec and `WireNonInterference`, and bounded stdin/stdout `camp-cite-cli`.
  - Canonical wire contract (`contracts/ctr13-wire-schema.json`), Gate 8 (`scripts/check_wire_contract.py`), local-only redacted oracle runner (`scripts/run_local_oracle.py`), `@[csimp]` + narrowed `ctorIdx._impl` checks in `Tools/AuditAxioms.lean`, and expanded negative gate self-tests.
- **Stage 0 — Repository scaffolding & governance:**
  - Apache-2.0 `LICENSE`, pinned Lean 4 toolchain (`lean-toolchain` -> `v4.37.1`), strict `lakefile.toml` options (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`), 4-compartment `CampCite` skeleton, offline `Tools.AuditAxioms`, `Tests.Smoke`, self-explaining Gates 1–7, `.githooks/pre-push`, slim governance docs, and Linux-only SHA/hash-pinned CI (`.github/workflows/ci.yml`).
