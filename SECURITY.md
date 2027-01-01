# Security policy

## Reporting vulnerabilities

Report security issues via GitHub Private Vulnerability Reporting on this repository. Do not open public issues or commit proof-of-concept payloads, credentials, or private reference documents to git.

## Supply-chain integrity

- Zero external Lake packages are permitted in `lakefile.toml` during Stages 0-3.
- All GitHub Actions in `.github/workflows/` are pinned to full 40-character commit SHAs with `persist-credentials: false` and minimal `permissions`.
- `elan` and the Lean toolchain archive are verified against hardcoded SHA-256 checksums before execution in CI.
- `CampCite.Core`, `CampCite.CTR13`, `CampCite.APA7`, `CampCite.HarvardAU`, and `CampCite.Export` forbid `IO`, `Lean.*`, and compile-time metaprogramming escape hatches (`#eval`, `initialize`, `elab`, `macro`, `set_option`).
- `Tools.AuditAxioms` is offline dev/CI tooling only and is never linked into shipping binaries.

## Data and copyright boundaries

- No secrets, student documents, real user/volume paths, or copyrighted *Cite Them Right* PDFs or verbatim text may enter git history.
- `scripts/check_hygiene.py` scans both the working tree and git history for forbidden paths and reference files.
