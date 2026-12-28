# Repository guide

- Architecture, compartment DAG, and TCB: [ARCHITECTURE.md](ARCHITECTURE.md)
- Review-time judgement standards: [CODING_STANDARDS.md](CODING_STANDARDS.md)
- Setup, hooks, CI policy, and PR workflow: [CONTRIBUTING.md](CONTRIBUTING.md)
- Gates, testing, and runbook: [docs/gates.md](docs/gates.md), [docs/testing.md](docs/testing.md), [docs/runbook.md](docs/runbook.md)
- Overview and proof scope: [README.md](README.md)

## Single gate command

- Run every local gate (prints exact fix hints and a plain-English proof summary): `python3 scripts/run_gates.py`
- Activate the pre-push hook once per clone: `git config core.hooksPath .githooks`

Do not wire into `essay-writer-public` during Stages 0-3.

## Non-mechanical boundaries (not caught by gates alone)

- **Copyright and IP hygiene:** Never commit *Cite Them Right* PDFs or verbatim handbook prose or examples. Tracked Lean tests use structurally isomorphic synthetic examples with RFC-reserved URLs (`example.org`); verbatim checks run only in gitignored `local-oracle/`.
- **Link 1 human checkpoint:** Lean proves spec-to-engine correctness only. Handbook fidelity (English prose to Lean spec) is established by the local verbatim handbook oracle and maintainer attestation, never by green CI alone.
- **Maintainer approval boundaries:** Ask for explicit maintainer approval before widening the 4-compartment DAG, adding any axiom beyond `{propext, Quot.sound, Classical.choice}`, raising LOC ceilings, adding per-file size exemptions, or finalizing the `explicitlyUnsupported` cut at Stage 2.

## Pull-request workflow

Work on a feature branch off `main`, run `python3 scripts/run_gates.py` locally, complete an independent code and security diff review, push through `.githooks/pre-push`, and wait for green Linux CI before merging.
