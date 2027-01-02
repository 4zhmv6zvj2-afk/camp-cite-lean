# camp-cite-lean

[![CI](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml)
![License](https://img.shields.io/badge/license-Apache--2.0-blue)

A referencing engine written in Lean 4 supporting UK Harvard (*Cite Them Right*, 13th ed., 2025), APA 7th edition, Australian Harvard (UNSW), and IEEE (*IEEE Reference Guide*, V 3.28.2025). It formats your sources into in-text citations and a reference list. If a source type needs manual judgment or is not supported, it refuses instead of guessing.

It is free and open source under Apache-2.0. No account, sign-in, subscription, or ads, and it runs offline on Apple Silicon Macs, Windows (x64), and Linux (x64).

## How accuracy is checked

The formatting rules for each style are written in Lean 4, a programming language that also checks mathematical proofs. Accuracy rests on two checks:

1. Lean 4 mathematically proves universal structural guarantees over valid inputs — sorting and ordering, BST lookup, suffix disambiguation, citation-order numbering, clean/normalized style runs, safe JSON wire encoding and decoding, and refusing unsupported source types instead of guessing — while per-source-type worked examples are verified end-to-end against the compiled `camp-cite-cli` binary via synthetic JSON golden vector suites (`Tests/CoreGoldenVectors.json`, `Tests/CTR13LeafVectors.json`, `Tests/APAGoldenVectors.json`, `Tests/HarvardAUGoldenVectors.json`, and `Tests/IEEEGoldenVectors.json`). It does not prove every style-book rule across all possible inputs.
2. Each style's rules are written against its published guide (*Cite Them Right* 13th ed., APA 7th ed., the UNSW Harvard guide, and the *IEEE Reference Guide* V 3.28.2025) and tested locally against private official-guide example sets (kept off GitHub for copyright reasons) alongside the public synthetic cross-style bank. Latest check (2027-01-02):
   - **UK Harvard (*Cite Them Right* 13th ed.):** `264/264` local official-guide check across all `200/200` named leaves.
   - **APA 7th:** `192/192` unified local official-guide check across all `37/37` named leaves.
   - **UNSW Australian Harvard:** `100/100` unified local official-guide check across all `25/25` named leaves (16 UNSW official + 9 AGPS/Style Manual, APA 7th, and AGLC4 fallback adaptations).
   - **IEEE (*IEEE Reference Guide*, V 3.28.2025):** `143/143` local official-guide check across all `32/32` named leaves (`II.A`–`II.T`) plus §I.A/§I.B in-text citations.
   - **Public synthetic cross-style bank:** `74/74` supported across all 4 styles (`2` marked unsupported for IEEE — generative-AI chat and feature film — where the official guide defines no reference format).

Always check your final reference list against your university's own guidelines before submitting.

## Using it

[Essay Writer](https://github.com/4zhmv6zvj2-afk/essay-writer) downloads this engine automatically and handles research, PDF reading, and Word exports.

For the standalone command-line tool, download a pre-built binary from [Releases](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/releases/latest). Binaries are unsigned (ad-hoc signed on macOS); verify your download with the attached `SHA256SUMS.txt` file.

## For contributors

```sh
git config core.hooksPath .githooks
python3 scripts/run_gates.py
```

- [ARCHITECTURE.md](ARCHITECTURE.md): project layout and what the engine relies on
- [CONTRIBUTING.md](CONTRIBUTING.md): setup, local checks, and pull request workflow
- [docs/gates.md](docs/gates.md): automated checks
- [docs/testing.md](docs/testing.md): proofs, synthetic tests, and private local checks
- [docs/runbook.md](docs/runbook.md): upgrades and release steps
- [CODING_STANDARDS.md](CODING_STANDARDS.md): code review standards
- [SECURITY.md](SECURITY.md): reporting security issues
- [THIRD_PARTY.md](THIRD_PARTY.md): third-party licenses and notices

## License

Apache License, Version 2.0. See [LICENSE](LICENSE).
