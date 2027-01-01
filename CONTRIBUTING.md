# Contributing

## Setup

1. Install `elan` (pinning the official release tarball and verifying its SHA-256 checksum) and ensure `~/.elan/bin` is on your `PATH`.
2. The repository pins its Lean 4 release in `lean-toolchain`. `lake` resolves it automatically via `elan`.
3. Activate the pre-push hook once per clone:

   ```sh
   git config core.hooksPath .githooks
   ```

## Local verification

Run the single gate command before pushing or opening a pull request:

```sh
python3 scripts/run_gates.py
```

The runner builds with `warningAsError = true` (set in `lakefile.toml`), runs `lake test`, audits compiled axioms and purity, checks compartments, file sizes, and hygiene, runs negative gate self-tests, and prints a plain-English proof summary.

## Pull-request workflow

1. Branch off `main`.
2. Keep changes scoped to one focused task (do not wire into `essay-writer` from this repository).
3. Run `python3 scripts/run_gates.py` locally and confirm every gate passes.
4. Complete an independent code review and security diff review.
5. Push through `.githooks/pre-push` (it scrubs `GIT_*` env vars, skips delete-only pushes, and always runs the full gate suite).
6. Wait for green CI before merging: non-docs pull requests need the full gate suite on `ubuntu-24.04` plus CLI smoke jobs on macOS arm64, Linux arm64, and Windows; docs-only pull requests need only the docs-only gate subset on `ubuntu-24.04`.

## CI and release policy

- `main` pushes and non-docs pull requests run the full gate suite on `ubuntu-24.04` to keep builds reproducible and runner usage minimal. Non-docs pull requests also run the existing CLI smoke jobs on macOS arm64 (`macos-latest`), Linux arm64 (`ubuntu-24.04-arm`), and Windows (`windows-latest`), which build `camp-cite-cli` and verify the wire contract on each platform; docs-only pull requests skip both the full gate suite and those smoke jobs.
- Pull requests changing strictly `docs/*` or root `*.md` run only `check_file_sizes.py`, `check_hygiene.py`, and `check_release_version.py` without installing or building Lean; non-PR events (`push` to `main`, `workflow_dispatch`, and any future tag trigger), empty, failed, or mismatched diffs, and all other paths fail closed to the full gate suite, and `.github/workflows/release.yml` remains uncached and clean-build.
- GitHub Actions are pinned to full 40-char commit SHAs with `persist-credentials: false`; most jobs use `permissions: contents: read`, except `.github/workflows/release.yml` `publish-draft-release` (`contents: write` under `environment: release`) and `.github/workflows/zizmor.yml` `zizmor` (`contents: read`, `security-events: write`, `actions: read`).
- Both `elan` and the Lean toolchain archive are verified against hardcoded SHA-256 checksums in `.github/workflows/ci.yml`.
- Releases (Stage 3+) are manual `workflow_dispatch` runs from `main` with annotated `vX.Y.Z` tags and privilege-separated build/publish jobs.
