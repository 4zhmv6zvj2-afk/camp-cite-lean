# Testing strategy

Verification is split into three distinct layers matching the two-problem boundary in [ARCHITECTURE.md](../ARCHITECTURE.md).

## 1. Machine-checked Lean 4 proofs (Link 2)

- Pure theorems over `CampCite.Core`, `CampCite.CTR13`, `CampCite.APA7`, `CampCite.HarvardAU`, `CampCite.IEEE` (`CampCite/IEEE/Proofs/*`), and `CampCite.Export` checked by Lean's kernel with `warningAsError = true` in `lakefile.toml`.
- Verified post-build by `Tools/AuditAxioms.lean` so no proof or private helper (`_private.*`) introduces extra axioms, `sorry`, `native_decide`, or compiler escape hatches.
- `CampCite/Core/Smoke.lean`, `CampCite/CTR13/Smoke.lean`, `Tests/Smoke.lean`, and `Tests/WireVectors.lean` exercise the build, wire codecs, and test driver end to end; Gate 3 runs the Environment auditor separately.

## 2. End-to-end synthetic golden CLI vectors

- Concrete per-source-type worked examples live in JSON golden vector suites under `Tests/` (`Tests/CoreGoldenVectors.json`, `Tests/CTR13LeafVectors.json`, `Tests/APAGoldenVectors.json`, `Tests/HarvardAUGoldenVectors.json`, and `Tests/IEEEGoldenVectors.json`), verified end-to-end against the compiled `camp-cite-cli` binary (plain text, italic/styled runs, cluster ordering, verdict, and diagnostics).
- Every vector is **structurally isomorphic** to its published style guide example: identical section ID, slots, punctuation, italics, and edge cases, using fresh synthetic authors, titles, and RFC-reserved `example.org` URLs.
- Universal mathematical properties (sorting, BST lookup, suffix disambiguation, IEEE citation-order numbering and no-en-dash range separation, totality/refusal, clean/normalized style runs, non-interference, and bounded wire codecs) remain proved in Lean 4 under `CampCite/*/Proofs/`.

## 3. Local verbatim handbook oracle (Link 1, human checkpoint)

- Stored exclusively under gitignored `local-oracle/` and `local-references/`.
- `scripts/run_local_oracle.py` refuses to run when any of `CI`, `GITHUB_ACTIONS`, `BUILDKITE`, `GITLAB_CI`, or `CIRCLECI` is set to `1`, `true`, or `yes` (case-insensitive), never echoes verbatim handbook text, and writes a redacted attestation (`local-oracle/attestation.json` with commit SHA, edition, pass/fail count, and hashed summary).
- Treated as a separate maintainer checkpoint alongside green CI (non-docs pull requests run the full gate suite on Linux plus cross-platform CLI smoke jobs; docs-only pull requests run the shorter docs-only gate subset).

## 3b. Cross-style question bank (3-bucket classification)

`scripts/run_cross_style_bank.py` runs `camp-cite-cli` (via `--cli`, `CAMP_CITE_CLI_PATH`, or `.lake/build/bin/camp-cite-cli`) across `harvard_ctr`, `apa7`, `harvard_au`, and `ieee` while keeping provenance and copyright strictly separated:

- **Bucket 1 (`public synthetic cross-style bank`):** Tracked in `Tests/CrossStyleSyntheticBank.json` with invented authors, titles, publishers, and RFC-reserved `example.org` URLs only; safe in CI and locally.
- **Bucket 2 (`official guide`):** Optional gitignored `local-oracle/cross-style/{ctr13,apa7,unsw,ieee}/` for private verbatim handbook/guide answers (including the IEEE Reference Guide V 3.28.2025 official-guide oracle); refused in CI (along with `--bank` paths targeting `local-oracle/` or `local-references/`).
- **Bucket 3 (`human-verified (not from official guide)`):** Optional gitignored `local-oracle/cross-style/cross-style-human/` for private human-agreed cross-style answers, reported separately so they are never conflated with official guide matches.

Path handling rejects `..` traversal and symlinks across ancestor components (allowing only root-owned OS `/var`, `/tmp`, and `/etc` symlinks), leaf paths, and all entries inside private subdirs (including non-`.json` files), reading files via `O_NOFOLLOW | O_NONBLOCK` regular-file descriptors. Summaries and optional `--write-attestation` output (`local-oracle/cross-style-attestation.json`, tightened with pre-write `fchmod` to mode `0600`) contain entry IDs, counts, fixed redacted reason codes, and digest only—never verbatim private text.

## 4. Negative gate self-tests & contract checks

- `scripts/tests/test_gates.py`, `scripts/tests/test_test_integrity.py`, `scripts/tests/test_compartments_examples.py`, `scripts/tests/test_traceability.py`, `scripts/tests/test_apa7_traceability.py`, `scripts/tests/test_harvard_au_traceability.py`, `scripts/tests/test_ieee_traceability.py`, `scripts/tests/test_traceability_golden.py`, `scripts/tests/test_core_golden_vectors.py`, `scripts/tests/test_apa7_security.py`, `scripts/tests/test_harvard_au_security.py`, `scripts/tests/test_ieee_security.py`, `scripts/tests/test_perf_bounds.py`, `scripts/tests/test_ieee_perf.py`, `scripts/tests/test_release_gates.py`, `scripts/tests/test_release_workflow.py`, `scripts/tests/test_local_oracle.py`, and `scripts/tests/test_cross_style_bank.py` run isolated negative fixtures, test-integrity checks (`scripts/check_test_integrity.py`, Gate 7b), security/DoS/input-validation checks, performance regression checks, and unit/security tests for `scripts/run_cross_style_bank.py` outside `CampCite/` and `Tests/` to verify that every gate catches planted violations and enforces O(N log N) latency bounds.
- `scripts/check_wire_contract.py` validates `contracts/ctr13-wire-schema.json`, `contracts/apa7-wire-schema.json`, `contracts/harvard-au-wire-schema.json`, and `contracts/ieee-wire-schema.json` against `camp-cite-cli` golden vectors; `scripts/check_core_golden_vectors.py` validates `Tests/CoreGoldenVectors.json` (Gate 8b), `Tests/APAGoldenVectors.json` (Gate 8c), `Tests/HarvardAUGoldenVectors.json` (Gate 8d), `Tests/CTR13LeafVectors.json` (Gate 8e), and `Tests/IEEEGoldenVectors.json` (Gate 8f); `scripts/check_traceability.py`, `scripts/check_apa7_traceability.py`, `scripts/check_harvard_au_traceability.py`, and `scripts/check_ieee_traceability.py` verify 1-to-1 parity between traceability ledgers (`contracts/ctr13-traceability.json`, `contracts/apa7-traceability.json`, `contracts/harvard-au-traceability.json`, `contracts/ieee-traceability.json`), section definitions (`CTRSection`, `APASection`, `HarvardAUSection`, `IEEESection`), universal Lean proof modules, and leaf golden vector suites (with `--strict-freeze` on Gate 9 failing on planned entries, candidate_unsupported entries, or implemented Section G leaves that lack `goldenFile`/`goldenVectors`, and on Gates 9b, 9c, and 9d failing on planned entries or implemented leaves that lack `goldenFile`/`goldenVectors`).

## Lean 4.37.1 notes

1. Use `List Char` (or pure algebraic AST ops) instead of `@[extern]` `ByteArray`-backed `String` ops inside specs and proofs so `rfl`/`decide` remain kernel-reducible.
2. `deriving Repr` on nested inductive types can emit `partial` helpers (rejected by `AuditAxioms.lean` in pure compartments); avoid or write explicit total instances.
3. In `Tools/AuditAxioms.lean`, use `info.value? (allowOpaque := true)` when walking axiom dependencies and `loadExts := false` when loading compiled `.olean` environments.
4. Use `String.trimAscii` (instead of deprecated `String.trim`) in Lean 4.37.1.
