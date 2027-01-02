# Threat model

This document defines the security boundaries, trust assumptions, and mitigations for `camp-cite-lean` across its formal Lean 4 kernel, bounded CLI wire surface, build/release supply chain, and copyright/IP controls.

## 1. Principals

| Principal | Role and trust level |
| :--- | :--- |
| **Repository maintainer** | Sole trusted human authority for `main`, annotated `vX.Y.Z` tags, `environment: release` approval, and local verbatim handbook oracle attestation. |
| **Upstream toolchain & CI providers** | `leanprover/elan`, `leanprover/lean4`, GitHub Actions runners, and pinned GitHub Actions repositories. Treated as hash-pinned supply-chain dependencies, never blindly trusted unpinned. |
| **Problem 2 caller (`essay-writer`)** | Upstream consumer responsible for PDF/API extraction, raw-text parsing, Unicode NFC normalization, `.docx` I/O, and invoking the referencing kernel. Treated as untrusted at the JSON wire boundary. |
| **External document & metadata inputs** | Arbitrary bibliographic metadata, titles, URLs, and citation clusters arriving from PDFs, web APIs, or user forms. Fully untrusted. |
| **End users** | Writers running `camp-cite-cli` (directly or via `essay-writer`) on local workstations. Must be protected against crashes, resource exhaustion, injection, and Trojan-Source/BiDi spoofing. |

## 2. Assets

1. **Formal proof integrity:** Lean 4 kernel proofs restricted to `{propext, Quot.sound, Classical.choice}`, with zero escape hatches (`sorry`, `native_decide`, `partial`, `opaque`, `unsafe`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, `panic!`) in `CampCite/` and proof modules.
2. **Traceability & wire contracts:** `contracts/ctr13-traceability.json` (200 frozen `CTRSection` constructors: all 200 named constructors implemented, 0 named `explicitlyUnsupported`), `contracts/apa7-traceability.json` (37 frozen `APASection` constructors: 37 implemented leaves, including `.ch09_other` in Chapter 9 with the rest in Chapters 10–11, 0 named `explicitlyUnsupported`), `contracts/harvard-au-traceability.json` (25 frozen `HarvardAUSection` constructors: 25 implemented leaves, 0 `explicitlyUnsupported`), `contracts/ieee-traceability.json` (32 frozen `IEEESection` constructors across `II.A`–`II.T`: 32 implemented leaves, 0 named `explicitlyUnsupported`), `contracts/ctr13-wire-schema.json`, `contracts/apa7-wire-schema.json`, `contracts/harvard-au-wire-schema.json`, and `contracts/ieee-wire-schema.json`.
3. **Copyright and IP hygiene:** Clean git history free of *Cite Them Right* (13th ed.) PDFs, verbatim handbook prose/examples, secrets, real user/volume paths, and non-RFC personal data.
4. **Release integrity:** Annotated `vX.Y.Z` tags on `main`, 4-platform binaries (`macos-arm64`, `linux-x64`, `linux-arm64`, `windows-x64`), `SHA256SUMS.txt`, `release-manifest.json`, and GitHub Release immutability.
5. **Host safety on user workstations:** Bounded memory, CPU, and I/O when `camp-cite-cli` processes untrusted JSON on `stdin`.

## 3. Trust boundaries

1. **Problem 1 vs. Problem 2 boundary:** `camp-cite-lean` owns only pure, deterministic, NFC-preconditioned document planning (`CitationDocument -> DocumentPlan`). Parsing PDFs, calling external APIs, and Unicode NFC normalization remain outside the Lean kernel in Problem 2.
2. **Compartment DAG (4 style siblings):** Dependencies flow strictly downward (`CampCite.CLI -> CampCite.Export -> {CampCite.CTR13, CampCite.APA7, CampCite.HarvardAU, CampCite.IEEE} -> CampCite.Core`), with zero cross-imports among `CTR13`, `APA7`, `HarvardAU`, and `IEEE`. Only `CampCite.CLI` may use `IO`; zero `Lean.*` imports are permitted anywhere under `CampCite/`; `Tools.AuditAxioms` is offline dev/CI tooling never linked into shipping binaries.
3. **Untrusted JSON wire boundary (`CampCite.CLI` / `CampCite.Export`):** All bytes entering `stdin` are untrusted until validated by `readBoundedStdin`, `decodeStyleRequestJson` (dispatching omitted/`"harvard_ctr"` to CTR 13th, `"apa7"` to APA 7th, `"harvard_au"` to UNSW Australian Harvard, and `"ieee"` to IEEE, rejecting unknown styles), and `CampCite/CLI/ByteBudget.lean` (pre-render worst-case output byte-budget estimation covering all four styles, including IEEE record fields and `UNSUPPORTED_SECONDARY_CITATION` diagnostics).
4. **Local oracle vs. git/CI boundary:** Copyrighted reference PDFs and verbatim oracle tests live strictly in gitignored `local-references/` and `local-oracle/`. `scripts/run_local_oracle.py` refuses CI environments and emits only redacted attestation metadata.
5. **CI validate/build vs. release publish boundary:** `validate` and `build-*` jobs run read-only (`permissions: contents: read`) with zero release write privileges; only `publish-draft-release` (gated behind `environment: release`) receives `permissions: contents: write` and updates one pre-created draft release only and does not create the draft.

## 4. Untrusted JSON wire surface & bounded CLI limits

`CampCite/CLI/Main.lean`, `CampCite/CLI/ByteBudget.lean`, and `CampCite/Export/Json.lean` enforce explicit, machine-tested resource and parsing bounds matching `contracts/ctr13-wire-schema.json`, `contracts/apa7-wire-schema.json`, `contracts/harvard-au-wire-schema.json`, and `contracts/ieee-wire-schema.json`:

| Bound | Limit | Enforcement point |
| :--- | :--- | :--- |
| Max `stdin` payload (`maxBytes`) | `1,048,576` bytes (1 MiB) | `readBoundedStdin` aborts chunked reads immediately once exceeded (`inputTooLarge`). |
| Max JSON nesting depth (`maxDepth`) | `32` | Total, stack-safe parser in `CampCite/Export/Json.lean` (`depthExceeded`). |
| Max JSON string length (`maxStringLen`) | `16,384` chars | String decoder in `CampCite/Export/Json.lean` (`stringTooLong`). |
| Max array/object elements (`maxElements`) | `1,024` | Collection decoder in `CampCite/Export/Json.lean` (`collectionTooLarge`). |

Additional wire-surface mitigations:

- **Zero `Lean.Data.Json`:** Avoids `partial` parsers, `IO`/`unsafe` compiler libraries, and ~110 MB `libLean.a` linkage.
- **Strict schema decoding:** Rejects duplicate object keys (`duplicateKey`), unknown fields (`unknownField`), invalid UTF-8, and malformed `\uXXXX` escapes (`invalidEscape`).
- **Post-unescape text & URL hygiene:** Every decoded string passes `CleanText` (`isForbiddenControl` per `CampCite/Core/CleanText.lean`, covering C0 `U+0000`-`U+001F`, DEL/C1 `U+007F`-`U+009F`, and further invisible/format code points including `U+00AD`, `U+034F`, `U+061C`, `U+180E`, `U+200B`, `U+200E`-`U+200F`, `U+2028`-`U+202E`, `U+2060`-`U+206F`, `U+FEFF`, interlinear annotation tags `U+FFF9`-`U+FFFB`, and Unicode tag characters `U+E0000`-`U+E0FFF`) and `NormalizedUrl` validation before entering `CampCite.CTR13`, `CampCite.APA7`, `CampCite.HarvardAU`, or `CampCite.IEEE`.
- **Output-amplification DoS bounds:** `CampCite/CLI/ByteBudget.lean` enforces a pre-render worst-case JSON output byte budget across all four styles (including IEEE repeated-citation expansion and `UNSUPPORTED_SECONDARY_CITATION` diagnostics) so adversarial small inputs cannot trigger unbounded output allocation.
- **Bounded structured errors:** Malformed inputs and unexpected CLI flags exit with status `2` and emit a typed JSON `WireError` on `stderr`, never partial bibliography output on `stdout`.
- **Proved wire invariants:** Bounded round-trip soundness (`decodeDocumentJson` / `decodeAPADocumentJson` / `decodeHarvardAUDocumentJson` / `decodeIEEEDocumentJson` / `decodeStyleRequestJson`), publisher-place non-interference (`WireNonInterference.lean`, `WireAPA7Proofs.lean`), static `accessedDate` non-interference (`isDynamicWeb = false` in `WireAPA7Proofs.lean`), and IEEE section/field non-interference (`CampCite/IEEE/Proofs/NonInterference.lean`, `CampCite/Export/WireIEEEProofs.lean`) are kernel-checked and verified against golden valid and rejection vectors in Gate 8 (`scripts/check_wire_contract.py`).

## 5. Lean TCB and Link 1 / Link 2 honesty

Compliance relies on two distinct links that are never conflated:

1. **Link 1 (English handbook -> Lean specification):** Lean cannot read English prose. Fidelity to *Cite Them Right* (13th ed., 2025) is outside the Lean kernel and is mitigated by the 1-to-1 `contracts/ctr13-traceability.json` ledger (Gate 9), independent human review, and the local verbatim handbook oracle (`scripts/run_local_oracle.py`).
2. **Link 2 (Lean specification -> Executing engine):** Machine-checked by Lean 4's kernel across all bounded structured documents, guarded by two-phase anti-cheat auditing:
   - **Pre-build (`scripts/check_prebuild_syntax.py`):** Comment/string-aware lexer run *before* `lake build` so compile-time `#eval`, `#run`, `initialize`, `builtin_initialize`, `@[init]`, `elab`, `macro`, `command_elab`, and inline `set_option` cannot execute during CI.
   - **Post-build (`Tools/AuditAxioms.lean`):** Walks every compiled constant by module origin (both public and `_private.*`) across `CampCite.*` and `Tests.*`, checking axioms, escape hatches, pure-compartment zero-IO, and transitive `Std.Data.*` purity.
3. **Explicit TCB items:** The Lean 4 kernel, Lean compiler and C runtime (`libuv`, `mimalloc`, `libgmp`), host OS/hardware, Problem 2 caller preconditions (Unicode NFC normalization and raw extraction), and—if Stage 4 selects Way 2—rule IR extraction plus the `<150`-line Python interpreter.

## 6. Supply-chain hash-pinning & release controls

- **Zero external Lake dependencies:** `lakefile.toml` permits zero `[[require]]` entries (enforced by Gate 4 `scripts/check_compartments.py`).
- **SHA-pinned GitHub Actions:** Every action in `.github/workflows/ci.yml` and `.github/workflows/release.yml` is pinned to a 40-character commit SHA with `persist-credentials: false`.
- **Hash-pinned `elan` and Lean 4 archives:** Both workflows download exact `elan` (`v4.5.0`) and `lean4` (`v4.37.1`) archives and verify hardcoded SHA-256 checksums before extraction or execution across Linux x64 (`ubuntu-24.04` / `ubuntu-22.04`), Linux arm64 (`ubuntu-24.04-arm`), macOS arm64 (`macos-latest`), and Windows x64 (`windows-latest`). Intel macOS is explicitly unsupported. `.github/workflows/release.yml` uses **zero mutable `actions/cache` steps**, downloading and verifying fresh upstream toolchain archives and rebuilding cleanly on every release run.
- **No shell injection in workflows:** `.github/workflows/release.yml` uses top-level `permissions: {}` and passes all workflow inputs and job outputs through step `env:` bindings rather than interpolating `${{ inputs.* }}` inside `run:` shell commands.
- **Local gate-stamp & annotated tag guard:** `scripts/run_gates.py` requires Python 3.12+, fails closed if `lean --version` cannot be determined, and writes an untracked `gate-stamp.json` (POSIX mode `0600`, 60-minute TTL, bound to `HEAD`, clean working tree, Lean/Python versions) inside `git rev-parse --git-dir`. `scripts/check_release_version.py` parses `lakefile.toml` with stdlib `tomllib` for the package `version`; only when invoked with `--check-stamp` does it read `leanVersion` from `gate-stamp.json` (rejecting missing, empty, or `"unknown"` values and mismatches against `lean --version`)—Gate 10 in `scripts/run_gates.py` and CI call it without that flag, while `scripts/tag_release.py` passes `--check-stamp`. `scripts/tag_release.py` refuses to tag off `main`, on a dirty tree, with a missing/stale/mismatched/world-readable stamp, or when the tag already exists locally or remotely.
- **Immutable published releases & draft-only uploads:** `publish-draft-release` verifies the remote annotated tag object via `gh api`, re-checks immediately before mutation that no non-draft release exists for the tag (and exactly one pre-created draft exists), verifies all per-platform `SHA256SUMS-*.txt` digests, records all packaged files (including any Windows runtime `*.dll` files) in `release-manifest.json`, and uploads assets directly to the verified draft release's `upload_url` (never `gh release upload` by tag name), re-checking `draft: true` after upload.

## 7. Copyright, IP, and repository hygiene

- `local-references/` and `local-oracle/` are gitignored from commit 1.
- Gate 6 (`scripts/check_hygiene.py`) scans both the working tree and full git commit history for forbidden paths (`local-oracle/`, `local-references/`, `.pdf`), real home or mounted volume paths, secret prefixes/private keys, literal `U+00B7`, and non-RFC email domains.
- Tracked synthetic golden CLI suites (`Tests/CoreGoldenVectors.json`, `Tests/CTR13LeafVectors.json`, `Tests/APAGoldenVectors.json`, `Tests/HarvardAUGoldenVectors.json`, `Tests/IEEEGoldenVectors.json`, and `Tests/CrossStyleSyntheticBank.json`) use structurally isomorphic synthetic data with synthetic RFC-reserved `example.org` and `10.5555/example.*` DOI URLs.

## 8. Release handoff to `essay-writer`

Stages 0-3 run in the public repository `4zhmv6zvj2-afk/camp-cite-lean` with zero wiring into `essay-writer`. Because copyright hygiene is enforced from commit 1, Stage 4 handoff supports two clean paths without exposing private handbook credentials to CI:

1. **Immutable release pins from this repository:** `essay-writer` pins an immutable `vX.Y.Z` tag, commit SHA, and artifact SHA-256 from published releases on `4zhmv6zvj2-afk/camp-cite-lean` (with GitHub Private Vulnerability Reporting and branch protection on `main` as ongoing controls).
2. **Maintainer-synced vendored artifact:** Commit a verified release artifact alongside `release-manifest.json`, `SHA256SUMS.txt`, and `THIRD_PARTY.md` (including `libgmp` LGPL compliance review if Way 1 native binaries ship) via a signed-off sync PR in `essay-writer`.
