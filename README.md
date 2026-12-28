# camp-cite-lean

Formally verified *Cite Them Right* (13th ed., 2025) referencing kernel written in Lean 4.

`camp-cite-lean` is the upstream proving kernel for `essay-writer-public` (Problem 1: pure deterministic referencing from clean structured documents). Real-world extraction, raw-text parsing, Unicode NFC normalization, `.docx` I/O, and MCP tools stay in `essay-writer-public` (Problem 2).

## Status

**Stages 0–3 complete (`v0.1.0` draft ready).** Covers Sections E, F, and G (`G1`–`G33`: 176 implemented source types, 24 explicit `unsupported` refusals), bounded JSON wire codec & CLI, 5,579 machine-checked theorems, and the local verbatim handbook oracle (231/231). Stage 4 wiring into `essay-writer-public` is planned separately.

## Proof Guarantees & Honest Boundary

Referencing compliance rests on two explicit links:

1. **Link 1 (Handbook -> Lean spec):** Lean cannot read English prose. Coverage and fidelity to *Cite Them Right* (13th ed.) are established by a 1-to-1 Section E/F/G traceability ledger, independent review, and a local verbatim handbook oracle (never committed to git).
2. **Link 2 (Lean spec -> Executing engine):** Machine-checked by Lean 4's kernel over all bounded structured documents, within the documented Trusted Computing Base (Lean 4 kernel, compiler/runtime or Stage 4 verified-IR interpreter, and caller preconditions such as Unicode NFC normalization).

## Quick Start

```sh
git config core.hooksPath .githooks
python3 scripts/run_gates.py
```

`run_gates.py` runs the full Stage 0 gate suite and prints a plain-English summary of build, axiom audit, purity, hygiene, and self-test status.

## Documentation

- [AGENTS.md](AGENTS.md) — slim repo guide and non-mechanical boundaries
- [ARCHITECTURE.md](ARCHITECTURE.md) — 4-compartment DAG and TCB
- [CODING_STANDARDS.md](CODING_STANDARDS.md) — review-time judgement bars
- [CONTRIBUTING.md](CONTRIBUTING.md) — setup, hooks, CI, and PR workflow
- [docs/gates.md](docs/gates.md) — deterministic gate catalog
- [docs/testing.md](docs/testing.md) — kernel proofs, synthetic examples, and local oracle
- [docs/runbook.md](docs/runbook.md) — Lean upgrades, oracle attestation, and release checklist
- [SECURITY.md](SECURITY.md) — vulnerability reporting and supply-chain integrity
- [THIRD_PARTY.md](THIRD_PARTY.md) — Lean 4 runtime and dependency notices

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
