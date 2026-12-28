# camp-cite-lean

[![CI](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/4zhmv6zvj2-afk/camp-cite-lean/actions/workflows/ci.yml)
![License](https://img.shields.io/badge/license-Apache--2.0-blue)

A UK Harvard referencing engine (*Cite Them Right*, 13th ed., 2025) written in Lean 4. It formats your sources into in-text citations and a reference list. If a source type needs manual judgment, it refuses instead of guessing.

It is free and open source under Apache-2.0. No account, sign-in, subscription, or ads, and it runs offline on Apple Silicon Macs, Windows (x64), and Linux (x64).

## How accuracy is checked

The formatting rules from *Cite Them Right* (13th ed.) are written in Lean 4, a programming language that also checks mathematical proofs. Accuracy rests on two checks:

1. Lean 4 checks mathematically that the engine follows those rules for every valid input.
2. Each rule is checked against *Cite Them Right* itself, reviewed, and tested locally against examples from the book (kept off GitHub for copyright reasons).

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
