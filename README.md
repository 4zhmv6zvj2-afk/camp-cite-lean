# camp-cite-lean

[![CI](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml)
![License](https://img.shields.io/badge/license-Apache--2.0-blue)

A referencing engine written in Lean 4 supporting UK Harvard (*Cite Them Right*, 13th ed., 2025), APA 7th edition, and Australian Harvard (UNSW). It formats your sources into in-text citations and a reference list. If a source type needs manual judgment or is not supported, it refuses instead of guessing.

It is free and open source under Apache-2.0. No account, sign-in, subscription, or ads, and it runs offline on Apple Silicon Macs, Windows (x64), and Linux (x64).

## How accuracy is checked

The formatting rules for each style are written in Lean 4, a programming language that also checks mathematical proofs. Accuracy rests on two checks:

1. Lean 4 mathematically proves core structural guarantees for valid inputs, such as the sorting algorithm and ordering rules, safe JSON encoding and decoding, refusing unsupported source types instead of guessing, and formatting examples checked at build time. It does not prove every style-book rule across all possible inputs.
2. Each style's rules are written against its published guide (*Cite Them Right* 13th ed., APA 7th ed., and the UNSW Harvard guide) and tested locally against private official-guide example sets (kept off GitHub for copyright reasons) alongside the public synthetic cross-style bank. Latest check (2026-12-29):
   - **UK Harvard (*Cite Them Right* 13th ed.):** `231/231` local official-guide check.
   - **APA 7th:** `116/117` local official-guide check across 28/32 implemented leaves (1 deferred truncation quote-stripping divergence; 4 leaves have no worked examples in the local set).
   - **UNSW Australian Harvard:** `42/44` local official-guide check across 14/16 UNSW official leaves (`42/42` on unambiguous rules; 2 deferred cases reflect comma/period disagreement across UNSW's own HTML pages; 2 official and 9 fallback leaves have no worked examples in the local set).
   - **Public synthetic cross-style bank:** `57/57` across all 3 styles.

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
