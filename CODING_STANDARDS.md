# Coding standards

These are review-time judgement bars only. Mechanical checks, banned constructs, and line limits live in `scripts/` and are cataloged in [docs/gates.md](docs/gates.md); do not duplicate them here.

## 1. Proof clarity over golfing

- Write explicit type signatures and readable proof steps. Never compress proofs, inline unrelated lemmas, or drop readability to stay under a file-size cap; split modules by section group (`G01`, `G02`, ...) instead.
- Reserve `CampCite/*/Proofs/` for universal mathematical invariants using pure algebraic AST operations over `@[extern]` string functions so `rfl` and `decide` stay kernel-reducible. Concrete per-source-type worked examples belong in allowlisted `Tests/*.json` golden CLI vectors bound in `contracts/*-traceability.json`.

## 2. Minimal, purposeful comments

- Fix types, constructor names, and helper boundaries before reaching for a comment.
- Comment only tool directives or counterintuitive *Cite Them Right* ("CTR", 13th ed.) rules, citing the exact section ID (for example, `CTR 13th G17.3`).
- Avoid section banners and line-by-line narration of what code already shows.

## 3. Section-aligned organization

- Keep one topic per small module with a matching proof/test file: extract shared checks first, split oversized groups by natural topic before adding rules, and never create catch-all files.
- Group rules, codecs, and universal invariant proofs by handbook section (`G01`, `G02`, ...), never by chronological PR or fix batches; keep concrete per-source-type worked examples in allowlisted `Tests/*.json` golden CLI vectors rather than `*_Examples*.lean` modules.
- Keep `CampCite/` free of throwaway fixtures; negative gate self-tests belong in `scripts/tests/`.

## 4. Single-owner consolidation

- Every mechanical invariant has one authoritative owner in `scripts/`. When a recurring bug appears, turn it into an executable check or negative self-test instead of adding prose warnings to `AGENTS.md` or this file.
- Keep gate failure messages self-explaining: state what broke and the exact command or rule to fix it.

## 5. Repository and IP hygiene

- Never commit real user home paths, mounted volume paths, secrets, student files, or literal `U+00B7` middle dots. Use placeholder names (`student`, `example`, `user`) and RFC-reserved domains (`example.com`, `example.org`, `example.invalid`) or `users.noreply.github.com`.
- Never copy verbatim prose or worked examples from *Cite Them Right* into tracked files; author structurally isomorphic synthetic examples instead.

## 6. Size exemptions

- Per-file non-blank line caps and total LOC ceilings are enforced mechanically. Request explicit maintainer approval before raising a ceiling or adding any file exemption.
