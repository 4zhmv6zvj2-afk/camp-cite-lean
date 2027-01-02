# Runbook

## Lean toolchain upgrade

1. Pick a stable `leanprover/lean4` release and obtain exact SHA-256 digests for all three release archives:
   - `lean-<ver>-darwin_aarch64.zip` (macOS Apple Silicon `arm64`)
   - `lean-<ver>-linux.tar.zst` (Linux `x64`)
   - `lean-<ver>-windows.zip` (Windows `x64`)
2. Update `lean-toolchain`, `.github/workflows/ci.yml` (`LEAN_VERSION`, `LEAN_LINUX_SHA256`), and `.github/workflows/release.yml` (`LEAN_VERSION`, `LEAN_MACOS_ARM64_SHA256`, `LEAN_LINUX_SHA256`, `LEAN_WINDOWS_SHA256`).
3. Update `THIRD_PARTY.md` if bundled runtime versions or licenses change.
4. Run `python3 scripts/run_gates.py` locally and verify green Linux CI (`Gates (ubuntu-24.04)`).

## Local verbatim oracle attestation (Stage 1+)

1. Confirm `local-references/` and `local-oracle/` remain gitignored (`git status --ignored`).
2. Run `python3 scripts/run_local_oracle.py` locally (never in CI).
3. Inspect the plain-English pass/fail summary and record that `local-oracle/attestation.json` matches the current commit SHA.
4. Never paste verbatim handbook prose or examples into PR descriptions, issues, or commit messages.

## Release checklist (Stage 3+)

1. **Prepare `main`:** Confirm `main` is clean, Python 3.12+ is available on `PATH` (or via `uv`), Linux CI (`Gates (ubuntu-24.04)`) is green, `lakefile.toml` `version = "X.Y.Z"` matches the latest dated `## X.Y.Z - YYYY-MM-DD` section in `CHANGELOG.md`, and all 8 contract assets in `contracts/*.json` (wire schema and traceability ledger for each of the 4 styles: `ctr13`, `apa7`, `harvard-au`, `ieee`) carry valid `schemaVersion` values.
2. **Generate a fresh gate stamp:** Run `python3 scripts/run_gates.py` on clean `main`. This runs all 21 gate steps (including Gates 8f, 9d, and 10) and writes untracked `gate-stamp.json` (mode `0600`, 60-minute TTL) inside `git rev-parse --git-dir`. Verify with:
   ```sh
   python3 scripts/check_release_version.py --tag vX.Y.Z --check-stamp
   ```
3. **Create the annotated tag (`scripts/tag_release.py`):**
   - Dry-run first: `python3 scripts/tag_release.py --tag vX.Y.Z --dry-run`
   - Create local annotated tag: `python3 scripts/tag_release.py --tag vX.Y.Z` (refuses non-`main` branches, dirty trees, missing/stale/mismatched/world-readable stamps, or duplicate local/remote tags).
   - Push the tag explicitly when ready: `git push origin refs/tags/vX.Y.Z` (or pass `--push`).
4. **Create the empty draft GitHub Release before running CI:**
   The `Protect release tags` ruleset blocks `GITHUB_TOKEN` from calling `POST /releases` on a locked `v*` tag. Create the empty draft first (with the maintainer token) so `publish-draft-release` updates it and uploads all assets on the first run:
   ```sh
   TAG_COMMIT=$(git rev-parse "refs/tags/vX.Y.Z^{commit}")
   gh api -X POST repos/4zhmv6zvj2-afk/camp-cite-lean/releases \
     -f tag_name="vX.Y.Z" \
     -f target_commitish="$TAG_COMMIT" \
     -f name="camp-cite-lean vX.Y.Z" \
     -F draft=true
   ```
5. **Run the 4-platform draft release workflow (`.github/workflows/release.yml`):**
   - Trigger manually via `workflow_dispatch` strictly from `refs/heads/main` with input `tag: vX.Y.Z`.
   - `resolve-tag` (`ubuntu-24.04`, read-only): enforces `refs/heads/main` and strict `vX.Y.Z` tag syntax, verifies the annotated tag object and `origin/main` ancestry, detaches at `tag_commit`, runs `check_release_version.py --tag vX.Y.Z --verify-git-tag`, refuses already-published releases for the tag (`contents: read` intentionally cannot list drafts), and emits `tag` and `tag_commit`.
   - 5 parallel read-only jobs (`needs: resolve-tag`), each downloading and SHA-256-verifying `elan`/`lean4` fresh without `actions/cache` (Intel macOS is explicitly unsupported):
     - `validate` (`ubuntu-24.04`): checks out `tag_commit`, runs full `run_gates.py`, `check_traceability.py --strict-freeze`, `check_release_version.py --tag vX.Y.Z --verify-git-tag`, and emits `axiom_audit_digest` and `traceability_summary`.
     - `build-macos` (`macos-latest`, asserts `uname -m == arm64` and `lipo -archs == arm64`, strips + ad-hoc signs `camp-cite-cli-macos-arm64`, verifies wire vectors, writes `SHA256SUMS-macos-arm64.txt`).
     - `build-linux` (`ubuntu-22.04`, strips `camp-cite-cli-linux-x64`, verifies wire vectors, logs `ldd`, writes `SHA256SUMS-linux-x64.txt`).
     - `build-linux-arm64` (`ubuntu-24.04-arm`, asserts `uname -m == aarch64`, strips `camp-cite-cli-linux-arm64`, verifies wire vectors, logs `ldd`, writes `SHA256SUMS-linux-arm64.txt`).
     - `build-windows` (`windows-latest`, extracts SHA-256-verified archives with `tar -xf`, verifies wire vectors on `camp-cite-cli-windows-x64.exe`, packages any emitted runtime DLLs, writes LF UTF-8 `SHA256SUMS-windows-x64.txt`).
   - `publish-draft-release` (`ubuntu-24.04`, `needs: [resolve-tag, validate, build-macos, build-linux, build-linux-arm64, build-windows]`, `environment: release`, `contents: write`): verifies every `SHA256SUMS-*.txt`, merges `SHA256SUMS.txt`, verifies the remote annotated tag via `gh api`, requires **exactly one pre-created draft release** for the tag (and refuses already-published releases), generates `release-manifest.json` (version, commit SHA, toolchain checksums, platform binary hashes/sizes plus all packaged files including any Windows `*.dll` files, axiom-audit digest, traceability summary, license, and third-party notice pointer), updates the draft with `-f tag_name="${RELEASE_TAG}"`, and uploads binaries, checksums, `release-manifest.json`, all 8 `contracts/*.json` contract assets, `LICENSE`, and `THIRD_PARTY.md` directly to the verified **draft** release's `upload_url`.
6. **Maintainer sign-off before publishing the draft:**
   - Review the draft release assets, `release-manifest.json`, and `SHA256SUMS.txt`.
   - Confirm local verbatim oracle attestation (`local-oracle/attestation.json`) matches the tagged commit SHA.
   - Record the `THIRD_PARTY.md` notice review (including `libgmp` LGPL compliance if shipping Stage 4 Way 1 native binaries).
   - When publishing via `gh api -X PATCH`, always include `-f tag_name="vX.Y.Z"` so GitHub does not rewrite the draft tag to `untagged-...`.
