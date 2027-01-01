# Changelog

All notable changes to this project will be documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

## 0.6.3 - 2027-01-01

### Added

- **Native Linux arm64 CI and draft release builds (PR #48):**
  - Added native `ubuntu-24.04-arm` build, smoke, and draft release packaging support in `.github/workflows/ci.yml` and `.github/workflows/release.yml`, with matching updates in `docs/runbook.md` and `scripts/tests/test_release_workflow.py`.
- **Non-tautological fail-capable test integrity Gate 7b (PRs #43, #44):**
  - Added `scripts/check_test_integrity.py`, `scripts/test_integrity_lean.py`, `scripts/test_integrity_py_checks.py`, `scripts/test_integrity_py_exprs.py`, and `scripts/tests/test_test_integrity.py`, wired into `scripts/run_gates.py`, and tightened existing Lean and Python test suites to reject vacuous, tautological, or silently skipping checks.

### Changed

- **Unused Core and CTR 13th helper pruning (PRs #46, #47):**
  - Removed unused string wrappers in `CampCite/Core/CleanText.lean` and `CampCite/Core/Contributor.lean`, and unused helper definitions in `CampCite/CTR13/Audit.lean`, `CampCite/CTR13/Disambiguate.lean`, `CampCite/CTR13/FormatCommon.lean`, and `CampCite/CTR13/InText.lean`.
- **Gate documentation alignment and `0.6.3` release metadata (PR #45):**
  - Aligned `AGENTS.md`, `docs/gates.md`, `docs/runbook.md`, `docs/testing.md`, and `scripts/check_traceability.py` `--strict-freeze` help with the live gate rules.
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.6.3` (wire `schemaVersion` remains `1`).

## 0.6.2 - 2026-12-30

### Fixed

- **APA 7th trailing delimiter-dot normalization (PR #41):**
  - Replaced `stripTrailingDotNoiseRev` and `finishCollapseDot` in `CampCite/APA7/FormatText.lean` with `isTrailingNoiseChar` and recursive `collapseDotRunRev` (with `collapseDotRunRev_clean` preserving `isCleanChars`): encountering a trailing comma, colon, semicolon, or whitespace resets `keepDot` to `false` so trailing delimiter-dot noise drops cleanly without adding a spurious period, while a preceding abbreviation period resets `keepDot` to `true` and terminal `?`/`!` punctuation is preserved.
  - Added the bound synthetic golden CLI regression vector `apa_reg_parent_agency_trailing_punct` in `Tests/APAGoldenVectors.json` and registered it in `contracts/apa7-traceability.json`.

### Changed

- **Golden CLI regression vectors for PR #38 rematch fixes (PR #40):**
  - Added 4 synthetic golden CLI regression vectors (`apa_rsi_contributor_subfields_and_endash` in `Tests/APAGoldenVectors.json`, `ctr13_rsi_sacred_text_empty_title` and `ctr13_rsi_mixed_trailing_punct_and_abbrevs` in `Tests/CoreGoldenVectors.json`, and `unsw_rsi_kana_and_hangul_given_names` in `Tests/HarvardAUGoldenVectors.json`), bringing total golden CLI vectors to `427/427`.
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.6.2` (wire `schemaVersion` remains `1`).

## 0.6.1 - 2026-12-30

### Fixed

- **Real-world metadata normalization, punctuation, and CLI budget hardening (PR #38):**
  - Tightened pre-flight output-size estimation in `CampCite/CLI/Main.lean` to account for `r.locator` and summed `title + legalCitation + locator` on APA 7th `11.6` constitutions, `r.identifier` on CTR 13th `G15`, multi-diagnostic `r.id` echoes across all three styles, and `SELF_SECONDARY_REFERENCE` diagnostics.
  - Fixed standalone straight single-quote `punct` token spacing (`inSQuote` pairing) and attached `...`/`…` ellipsis punctuation without spurious leading spaces across all three styles (`CampCite/Core/Title.lean`, `CampCite/APA7/FormatText.lean`).
  - Hardened CTR 13th formatting across messy inputs: missing-container `G2.7` newspapers, empty-title `G1.1`/`G1.12` books and sacred texts, closing double-quote terminal punctuation, `G10.5` Act title stray dots, creatorless in-text title dots, `G19.13b` 20-word truncation (`—` breaks and trailing-punctuation stripping), and consistent trailing `,`/`:`/`;`/duplicate-dot normalization across bibliography, in-text, disambiguation, and sorting.
  - Hardened APA 7th formatting: whitespace-only `legalCitation` handling across `Ch11_Legal.lean` and `Ch09_Sort.lean`, constitution status-note/year comma separation, empty-title `11.8` hearing spacing, trailing `:`/`;` normalization across contributor/metadata fields, and dotted-initial spacing (`A.B.` -> `A. B.`) preserving hyphenated/en-dashed initials.
  - Hardened Australian Harvard (UNSW) formatting: preserved CJK/Kana/Hangul multi-character given names in `expandWordToInitials`, included name particles in parenthetical lead-initial disambiguation, collapsed stray double dots (`..`) while preserving triple-dot ellipses (`...`), and stripped trailing `,`/`:`/`;` before parsing editions.
  - Added 5 synthetic golden CLI regression vectors (`422/422` total passing) and bumped `lakefile.toml` and `camp-cite-cli --version` to `0.6.1` (wire `schemaVersion` remains `1`).

## 0.6.0 - 2026-12-30

### Added

- **100% named source-type coverage across all three styles (CTR 13th `200/200`, APA 7th `37/37`, Harvard AU `25/25`):**
  - Added `CampCite/CTR13/Sections/G19c_Design_Visual.lean` implementing the final 13 visual and design CTR 13th Edition source types (`G19.13a` inscriptions on monuments, `G19.13b` inscriptions on structures with 20-word ellipsis truncation, `G19.14` graffiti, `G19.15` silhouettes, `G19.16` collages, `G19.16a` digital collages, `G19.17` cinemagraphs, `G19.18` body art in books/online/on-person, `G19.19` packaging, `G19.22` mood boards, `G19.23` postcards, `G19.24` logos, and `G19.25` sewing/knitting patterns), bringing named CTR 13th coverage to `200/200` (`0` named unsupported).
  - Kept `.explicitlyUnsupported` refusal proved and tested for unknown dynamic section codes (`isUnsupported_iff_explicitlyUnsupported` in `CampCite/CTR13/Proofs/Totality.lean` and dynamic refusal vectors in `contracts/ctr13-wire-schema.json`, `Tests/CoreGoldenVectors.json`, and `Tests/HardeningSections.lean`).
  - Added 21 synthetic RFC-reserved golden CLI vectors in `Tests/CTR13LeafVectors.json` covering all 13 `G19c` sections and their multi-variant handbook forms, bound in `contracts/ctr13-traceability.json`.

### Changed

- **Proof deduplication, golden-vector migration, and tighter LOC governance (PRs #32, #33, #34):**
  - Extracted shared strict-order and helper lemmas (`CampCite/Core/OrderProofs.lean`, `CampCite/Core/ProofHelpers.lean`), migrated concrete per-source-type worked examples to end-to-end JSON golden CLI vectors (`Tests/CTR13LeafVectors.json`, Gate 8e, fail-closed allowlisted traceability), banned `*_Examples*.lean` modules in Gate 4, and lowered the total tracked source LOC ceiling to `35,000`.
- **100% local official-guide verification & `0.6.0` release metadata:**
  - Updated `README.md` with dated (2026-12-30) 100% verification results across UK Harvard (*Cite Them Right* 13th ed. `264/264` across all `200/200` named leaves), unified APA 7th (`192/192` across all `37/37` named leaves), unified UNSW Australian Harvard (`100/100` across all `25/25` named leaves), and the public synthetic cross-style bank (`57/57`).
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.6.0` (wire `schemaVersion` remains `1`).

## 0.5.0 - 2026-12-30

### Fixed

- **APA 7th and UNSW Harvard official-guide alignment (PR #30):**
  - Preserved opening quotation marks when truncating 20-word APA 7th social-media titles in `CampCite/APA7/Ch10_SocialWeb.lean`, backed by synthetic Lean proofs in `CampCite/APA7/Proofs/Ch10a_Examples.lean` and `Ch10b_Examples.lean`.
  - Standardized terminal periods on UNSW generative AI tool and chat references in `CampCite/HarvardAU/UNSW_AI.lean` (reconciling `contracts/harvard-au-traceability.json`) and preserved accessed dates alongside DOIs on UNSW e-books (`unsw_book`) in `CampCite/HarvardAU/FormatCommon.lean`, with synthetic proofs in `CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean` and `UNSW_ExamplesB.lean`.
- **Australian Harvard fallback verification against primary official guides (AGLC4, AGPS/Style Manual, UNSW AI, APA 7th):**
  - Expanded `auCourtEncodedTokens` in `CampCite/HarvardAU/Fallback_AGLC_LegalMatch.lean` with all AGLC4 2.2.3 Australian authorised report series (`Qd R`, `St R Qd`, `QSR`, `SASR`, `SALR`, `WAR`, `WALR`, `Tas R`, `Tas SR`, `Tas LR`, `ACTLR`, `ACTR`, `NTLR`, `NTR`, `SR (NSW)`, `NSWR`, `VLR`) and AGLC4 2.3.1 unique court identifiers (`HCASL`, `FamCA`, `FamCAFC`, `ACTCA`, `NSWCCA`, `NTCA`, `NTCCA`, `SASCFC`, `TASCCA`, `TASFC`, `TASCC`) so redundant parenthetical court names are omitted per AGLC4 2.2.6.
  - Joined Australian statute pinpoints in `CampCite/HarvardAU/Fallback_AGLC_Ch03_Legislation.lean` after `(Jurisdiction)` with a space instead of a comma per AGLC4 3.1.4 while keeping non-Australian legislation formatting unchanged.
  - Added `conferenceLocation` fallback for `agps6_conference_published` in `CampCite/HarvardAU/Fallback_AGPS6_Conferences.lean`, optional `genre` descriptor emission (preserving `GENERIC_FALLBACK_USED` warning) for `agps6_other` in `CampCite/HarvardAU/Fallback_AGPS6_Other.lean`, and `containerTitle` store/platform fallback for `apa_software` and `apa_mobile_app` in `CampCite/HarvardAU/Fallback_APA_Ch10_Software.lean`.
  - Added matching synthetic kernel-checked Lean 4 theorems in `CampCite/HarvardAU/Proofs/Fallback_Examples.lean` and RFC-reserved golden vectors in `Tests/HarvardAUGoldenVectors.json`.

### Changed

- **CI and release pipeline acceleration (PRs #28, #29):**
  - Parallelized post-build CI gates and OS smoke jobs (`macos-latest`), streamlined release workflow packaging, and tightened digest/atomic-replace tests.
- **100% local official-guide verification & `0.5.0` release metadata:**
  - Updated `README.md` with dated (2026-12-30) 100% verification results across UK Harvard (*Cite Them Right* 13th ed. `231/231`), unified APA 7th (`184/184`), unified UNSW Australian Harvard (`100/100` across all `25/25` implemented leaves), and the public synthetic cross-style bank (`57/57`).
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.5.0` (wire `schemaVersion` remains `1`).

## 0.4.4 - 2026-12-29

### Added

- **Per-citation date suppression (`suppressDate` on `CitationItem`):**
  - Added optional `suppressDate : Bool := false` on `CampCite.Core.CitationItem` (encoded when `true` and omitted when `false` to preserve wire `schemaVersion = 1` backward compatibility), with updated round-trip proof in `CampCite/Export/WireCoreItemProofs.lean`.
  - Honored `suppressDate` across `CampCite.APA7` (`Ch08_InTextItem`, `Ch08_InText`), `CampCite.CTR13` (`InText`), and `CampCite.HarvardAU` (`UNSW_InText`, `UNSW_Disambiguate`), omitting the primary date in parenthetical, narrative, and secondary citations (avoiding leading commas before `cited in` / `as cited in`) and preventing date-suppressed items from deduplicating or collapsing with dated items.
- **APA 7th §10.13 music recording section (`10.13_music`):**
  - Added `APASection.ch10_13_music` (`"10.13_music"`) and `Ch10_Audiovisual.formatMusic` for standalone albums (`*Album* [Album]`) and songs on albums (`Song [Song]. On *Album*.`) using release year only, authorless italic-album vs quoted-song in-text styling, stacked `[Recorded by ...]` descriptors, and `(Original work recorded YYYY)` via parameterized `originalWorkSegments`.
- **Non-blocking generic fallback warning (`GENERIC_FALLBACK_USED`):**
  - Emitted a `.warning` diagnostic (`GENERIC_FALLBACK_USED`) on APA 7th `other` (`ch09_other`, never `10.16` webpages) and Harvard AU `agps6_other` records so generic fallback references remain `ready` while clearly flagging that no specific source template matched.

### Fixed

- **Sentence-case title breaks and leading opening delimiters (`CampCite/Core/Title.lean`):**
  - Updated `joinTokens` to reset capitalization after sentence-ending `?` or `!` (both standalone punctuation tokens and word tokens ending with `?` or `!`) while keeping words after `:` lowercase for UNSW minimal sentence case.
  - Updated `capitalizeClean` to preserve leading opening delimiters (`(`, `[`, `{`, `'`, `"`, `“`, `‘`) and uppercase the first character following them while lowercasing the remaining characters using a tail-recursive accumulator helper (`capitalizeCharsGo` + `List.reverseAux`) with full `isCleanChars` preservation proofs.
- **Harvard AU (`CampCite.HarvardAU`) reference and in-text formatting fidelity:**
  - Extracted shared `FormatCommon.validAccessedAU?` and `FormatCommon.appendArchiveOrOnlineTail` (reused in `UNSW_Theses`, `UNSW_Books`, and `UNSW_News`, removing duplicated local archive logic).
  - Updated `formatBook` to render editors as `<names> (ed.)` / `<names> (eds)` when authors are also present, separate `partLabel` with a terminal period before the contributed note, emit `genre` and formatted `version` after publisher/place, and finish with `appendArchiveOrOnlineTail`.
  - Updated `formatReport` to emit `partLabel` after title/year alongside lowercased `genre` when `formatReportNumberUNSW?` returns `none`.
  - Updated `formatWebpage` to emit `cleanGenre? r.genre` (such as `media release`) between title/year and site name.
  - Updated `recordDateText` so `unsw_tv_program` in-text citations prepend `Day Month` before the year when available.
  - Updated `formatTvEpisode` to render italic episode title `: ` roman maximal-case series title ` Year` before genre/publisher/place/date, keeping in-text citations quoted; updated `formatOnlineVideo` to insert a comma before the year on title-led entries.
- **APA 7th secondary citation `.noDate` primary handling (`CampCite/APA7/Ch08_InTextItem.lean`, `CampCite/APA7/Ch08_InText.lean`):**
  - Split single-item rendering into `CampCite/APA7/Ch08_InTextItem.lean` (keeping `isAttachingPunct`, `formatPrefix`, `formatSuffix`, and `joinNamesInText` private to that module), omitted `n.d.` before `as cited in` when the primary record has `date == .noDate` and is non-legal in both parenthetical and narrative secondary citations (keeping `n.d.` on non-secondary citations and undated secondary sources), and omitted the leading comma when no prefix date or author precedes `as cited in`.
- **Local oracle relative `--out` path handling (`scripts/run_local_oracle.py`):**
  - Resolved `out_path` before calling `relative_to(root)` and fell back to `out_path.as_posix()` when outside `--root`.

## 0.4.3 - 2026-12-29

### Fixed

- **UNSW social media genre casing & CTR 13th `G3.3`/`G3.4` traceability notes (PR #23):**
  - Lowercased the `X post` social-media genre label in `CampCite/HarvardAU/UNSW_SocialMedia.lean` (with synthetic proof coverage in `CampCite/HarvardAU/Proofs/UNSW_ExamplesA.lean` and an updated cross-style synthetic bank expectation).
  - Reconciled `G3.3` and `G3.4` DOI notes in `contracts/ctr13-traceability.json` with the verified implementation.
- **APA 7th and UNSW Australian Harvard official-guide fixes (PR #24):**
  - Fixed 11 APA 7th formatting and matching bugs across `Ch10_Books`, `Ch10_Periodicals`, `Ch10_Reports`, `Ch10_SocialWeb`, `Ch11_LegalMatch`, `FormatDates`, `FormatFields`, `FormatMeta`, `FormatText`, and `Section` (word-bounded agency-prefixed report numbers, journal season when month is absent, full reference-work dates, journal `archiveId` placement, book illustrators from `otherContributors`, repository report `archiveId`/`archive`, em-dash word boundary in 20-word social truncation, plain forum usernames without forced `@`, reference-work container version and post-container genre brackets, post-em-dash sentence case, and `C.F.R.`/US state administrative code recognition).
  - Fixed 7 UNSW Australian Harvard formatting and disambiguation bugs across `UNSW_News`, `UNSW_Books`, `UNSW_Reports`, `UNSW_Audiovisual`, `UNSW_Conferences`, `UNSW_Disambiguate`, `FormatCommon`, and `CampCite/Core/Title.lean` (newspaper day/month-before-year dates, unattributed italicized newspaper in-text titles and accessed/database archive tails, e-book genre rendering and online `publisherPlace` suppression, lowercased report genre when `reportNumber` is absent, sentence-case capitalization after `?`, `publisherPlace` before online video format labels, and non-duplicated `paper presented at the`).
  - Added 20 fresh synthetic kernel-checked Lean proofs covering the fixes across `CampCite/APA7/Proofs/` and `CampCite/HarvardAU/Proofs/`, and updated affected synthetic UNSW golden vectors.

### Changed

- **Dated local official-guide checks & release metadata:**
  - Updated `README.md` with dated (2026-12-29) verification results: UK Harvard (*Cite Them Right* 13th ed.) `231/231`, APA 7th `116/117` (across 28/32 implemented leaves; 1 deferred truncation quote-stripping divergence; 4 leaves without worked examples in the local set), UNSW Australian Harvard `42/44` (across 14/16 UNSW official leaves; `42/42` on unambiguous rules; 2 deferred cases where UNSW's own HTML pages disagree on comma/period punctuation; 2 official and 9 fallback leaves without worked examples in the local set), and Bucket 1 public synthetic cross-style bank `57/57`.
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.4.3` (wire `schemaVersion` remains `1`).

## 0.4.2 - 2026-12-29

### Fixed

- **APA 7th abbreviation handling in sentence and container casing:**
  - Added `isAbbrevStem`, `isWordSubtitleBreak`, `commonAbbrevs`, and `isHardSubtitleBreakChar` in `CampCite/APA7/FormatText.lean` and tracked preceding lowercased tokens in `joinTokensAPA`, `renderContainerTitle`, and `renderTextSentence` so single-letter/dotted abbreviations (e.g., `E. coli`, `S. cerevisiae`), `et al.`, and common abbreviations (`cf.`, `vs.`, `dr.`, `mr.`, `ms.`, `mrs.`, `prof.`, `st.`, `etc.`, `fig.`, `figs.`, `eq.`, `approx.`, `ca.`, `viz.`, `ibid.`, `vol.`, `pp.`, `eds.`, `jr.`, `sr.`) do not trigger capitalization of the following word, while sentence-ending periods (e.g., `Study one. Next phase`, `Part 1. Overview`) and hard subtitle breaks (`:`, `?`, `!`, `—`) still do.
  - Added kernel-checked sentence-case proof examples in `CampCite/APA7/Proofs/SentenceCase.lean` (exported from `CampCite/APA7.lean`).

### Changed

- **Shared BST, ordering, and suffix-group running-index proofs:**
  - Extracted shared `CampCite/Core/BST.lean`, `CampCite/Core/Ordering.lean`, `CampCite/Core/SuffixGroups.lean`, and `CampCite/Core/SuffixProofs.lean` (exported from `CampCite/Core.lean`), added permutation/length/`nodup` proofs in `CampCite/Core/MergeSort.lean`, and moved `CampCite/CTR13/Disambiguate.lean`, `CampCite/APA7/Ch08_Disambiguate.lean`, and `CampCite/HarvardAU/UNSW_Disambiguate.lean` onto the shared helpers.
  - Added `cmpBibSortKey` strict-order proofs (`eq_iff`, `asymm`, `lt_irrefl`, `lt_trans`) and `renderBibliographyFast_ordered_sorted` / `renderBibliographyFast_sorted` in `CampCite/CTR13/Proofs/SortOrder.lean`.
  - Added direct index-level `lookupRecord` (`sound`/`complete`) and `suffixFor` (`excluded_none`, `agrees_with_group_assign`, `singleton_none`, `unique_in_group`) proofs across `DocIndex` (`CampCite/CTR13/Proofs/Disambiguation.lean`), `APADocIndex` (`CampCite/APA7/Proofs/Disambiguation.lean`), and `HarvardAUDocIndex` (`CampCite/HarvardAU/Proofs/Disambiguation.lean`), alongside `isDupInTree_false_of_nodup` (`APADocIndex`, `HarvardAUDocIndex`) and `clampEtAlCount_le` (`APA7`).
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.4.2` (wire `schemaVersion` remains `1`).

## 0.4.1 - 2026-12-29

### Fixed

- **Blank/filler Unicode rejection and `harvard_ctr` blank `record_id` audit:**
  - Added `U+115F`, `U+1160`, `U+17B4`, `U+17B5`, `U+FFA0`, and `U+FFFC` to `CampCite.Core.isBlankChar`, routed `isIllegalUrlChar` and `Title.isPunctOnlyChar` through `isBlankChar` so blank filler-only authors, titles, IDs, URLs, and DOIs are rejected/diagnosed across `harvard_ctr`, `apa7`, and `harvard_au` while preserving `U+FE00`/`U+FE0F` emoji variation selectors in titles.
  - Added `EMPTY_RECORD_ID` error diagnostic emission in `CampCite.CTR13.Audit` on blank record IDs (matching `APA7` and `HarvardAU`) and included `r.id` in `ctrRecordBibJsonBytes`.
- **Sanitized `WireError` previews:**
  - Filtered `isForbiddenControl` characters (including C0/C1 controls, ANSI escapes, BiDi controls, and newlines) inside `WireCodec.truncatePreview` before length truncation so `WireError` JSON messages never echo raw forbidden control/BiDi/newline characters while preserving printable Unicode and serializer-layer escaping.
  - Bumped `lakefile.toml` and `camp-cite-cli --version` to `0.4.1` (wire `schemaVersion` remains `1`).

## 0.4.0 - 2026-12-29

### Added

- **Australian Harvard (`CampCite.HarvardAU`) kernel and multi-style dispatch:**
  - Added the sibling `CampCite.HarvardAU` compartment (PRs #13, #14) covering the UNSW Sydney Harvard Referencing Guide (including February 2025 generative AI templates) alongside AGPS 6th, APA 7th, and AGLC4 AU-first fallback adaptations, keeping `CTR13`, `APA7`, and `HarvardAU` strictly isolated within the 5-compartment DAG.
  - Added `"style": "harvard_au"` wire dispatch, `contracts/harvard-au-wire-schema.json`, `contracts/harvard-au-traceability.json` (Gate 9c with `--strict-freeze`), `Tests/HarvardAUGoldenVectors.json`, and Lean proofs (`SortOrder`, `Totality`, `Disambiguation`, `NonInterference`, `UNSW_ExamplesA`, `UNSW_ExamplesB`, `Fallback_Examples`).

### Fixed

- **Harvard AU formatting, Unicode, legal matching, disambiguation, and audit hardening:**
  - Split shared character/Unicode helpers into `CampCite.HarvardAU.FormatChars` with Latin-1 and Latin Extended-A uppercasing for initials and leading capitalization while preserving internal-uppercase brand tokens (e.g., `iOS app`, `ePub reader`).
  - Accepted compact `vol.`/`no.`/`iss.`/`art.` prefixes, omitted bare `1.` editions, stripped stray trailing periods before edition suffixes and across titles/genres/dataset descriptors, kept bare `>= 1000` numeric editions verbatim rather than converting years to ordinals, collapsed repeated leading `version` tokens and fixed uppercase `V` prefixes, and preserved uppercase `>= 2`-letter/slash/single-letter-hyphen acronyms, standalone `I`, and hyphen-segmented minimal container casing.
  - Tightened AU report identifier boundaries (`Cat. no.1301.0`, `No.14`, occasional/background/information/monograph/ISSN/ISBN), word-bounded social-media platform matching and lowercase platform capitalization, duplicate `paper presented at ` stripping, AI chat genre capitalization, digit-led `.statute` `s.`/`ss.` prefixes, dataset bracket/period cleanup, `export.arxiv.org`/`.html`/query-stripped arXiv normalization, and `@`/`u/`/`r/` handle sort-key stripping.
  - Hardened AGLC4 legal matching and AU legislation formatting: rejected range dashes after digits and dotless statute markers, accepted short mixed-case reporter tokens structurally, matched standalone years inside balanced parentheticals and leading `YYYY,`/`YYYY <digits>` forms, word-bounded court and non-AU jurisdiction checks, normalized dotted/`Commonwealth` AU jurisdiction aliases, prevented double years on enacted-year titles, placed collision suffixes `(YYYYb)` outside `(Cth)`, and ordered titleless AU legislation citations before `(Cth)`.
  - Included `secondaryOnly` orgs and canonical names without `shortName` in org abbreviation collision checks, unified sole-org and mononym collision keys, and emitted `MISSING_ACCESSED_DATE` for `isDynamicWeb` DOI records and `apa_preprint` arXiv URL fallbacks without a DOI or accessed date.
- **Gate 9c containment, CLI estimator hardening, and release packaging:**
  - Enforced strict path containment (`..` traversal, absolute paths, symlink components and parents, and resolved directory bounds) in `scripts/traceability_common.py` and `scripts/check_harvard_au_traceability.py`.
  - Charged empty-cluster `id`/`EMPTY_CLUSTER` overhead, multi-diagnostic `quote` item overhead, and `explicitlyUnsupported` section ID length in `CampCite.CLI.Main`.
  - Added `contracts/harvard-au-wire-schema.json` and `contracts/harvard-au-traceability.json` to `.github/workflows/release.yml` asset uploads and bumped `camp-cite-cli --version` to `0.4.0` (wire `schemaVersion` remains `1`).

## 0.3.2 - 2026-12-29

### Added

- **APA 7th ongoing date ranges (`isOngoing`):**
  - Added optional `isOngoing : Bool := false` on `APARecord` and the `schemaVersion: 1` APA wire contract (`WireAPARecord`, `WireCodecAPA7`, `WireAPA7Proofs`) so open-ended ongoing series (e.g., podcasts) render `YYYY–present` with hyphenated disambiguation suffixes (`2015–present-a`), while closed `endYear` ranges continue to take precedence and `CampCite.Core`/`CampCite.CTR13` remain untouched.

### Fixed

- **APA 7th TV episode executive producers (`Ch10_Audiovisual`):**
  - Removed the deduplication filter in `formatAvEpisode` when non-EP creators lead so a contributor who is both writer/director and executive producer appears in both the lead creator slot and the `In X. Name (Executive Producer), Series.` clause per APA 7th §10.13, while suppressing the duplicate `In` clause when executive producers are the sole lead creators.
- **APA 7th dropping particles in disambiguated citations (`Ch08_Disambiguate`):**
  - Updated `personInTextNameAPA` to retain dropping particles when lead-author initials are emitted for disambiguation (e.g., `C. de Gaulle`) while leaving `withInit = false` and `CampCite.Core.personInTextName` (`CTR13`) unchanged.
- **APA 7th general AI tool version formatting (`Ch10_DataSoftware`, `FormatFields`):**
  - Added shared `cleanVersionBody?` and emitted the cleaned raw version parenthetical for `10.10_ai_tool` (e.g., `(8B-Instruct)`, `(June 2 version)`) without prepending `Version `, matching September 2025 APA guidance while keeping `software`, `app`, and `dataset` on `formatVersionAPA?`.
- **APA 7th bare ordinal editions (`FormatFields`):**
  - Updated `formatEditionAPA?` to normalize non-zero bare ordinal strings (`1st`, `2nd`, `3rd`, `5th`, case-insensitive) to `<n><suffix> ed.` without duplicating `ed.` on already-suffixed editions.
- **APA 7th multi-word and `r/` audiovisual/social handles (`FormatFields`):**
  - Preserved whitespace-containing bare handles in `normalizeHandleAPA?` without prepending `@` (e.g., `[Word Guide].`), preserved `r/`/`R/` handles alongside `u/`/`U/` without prepending `@`, and kept single-token bare handles (e.g., `coastallab` -> `@coastallab`) and `@handle` forms unchanged.
- **APA 7th untitled anonymous audiovisual works (`Ch10_Audiovisual`):**
  - Added shared `stripLeadingSpaceClean` in `FormatFields` (reused across `Ch10_Audiovisual`, `Ch08_Disambiguate`, `Ch10_SocialWeb`, and `Ch10_Preprints`) and emitted the bracketed descriptor (plus `partLabel` for untitled episodes) terminated with a period when `title` is empty while continuing to report `MISSING_TITLE`.
- **APA 7th social handle sort keys (`Ch09_Sort`, `FormatFields`):**
  - Moved `stripHandleSigilChars` to `FormatFields` and stripped leading social handle sigils (`@`, `u/`, `U/`, `r/`, `R/`) before `foldSortChars` on mononym/handle authors in `apaContributorSortKey` so handles sort alphabetically by name (e.g., `u/climate_data` under `c`, `@alpha_lab` under `a`).
- **Release contract assets and CLI metadata:**
  - Added `contracts/apa7-wire-schema.json` and `contracts/apa7-traceability.json` to `.github/workflows/release.yml` asset uploads.
  - Updated `camp-cite-cli --version` to `0.3.2`.

## 0.3.1 - 2026-12-29

### Fixed

- **APA 7th secondary-only records (`secondaryOnly`):**
  - Added optional `secondaryOnly : Bool := false` on `APARecord` and the `schemaVersion: 1` APA wire contract (`WireAPARecord`, `WireCodecAPA7`, `WireAPA7Proofs`) so secondary-citation primaries are excluded from the bibliography, section diagnostics, and disambiguation/suffix indices without triggering personal communication formatting (preserving existing `inTextOnly: true` personal communication behavior).
- **APA 7th `hasEtAl` in bibliography author lists:**
  - Added shared `FormatCommon.joinRefAuthorsWithEtAl` and wired `hasEtAl` into `formatAuthorDateHead`, `formatAvCreators`/`formatAvHead`, and `formatSocial` so truncated author lists render `Name, A., et al.` (without `&`) while preserving role suffixes after `et al.`.
- **APA 7th trailing single-letter title casing:**
  - Updated `renderContainerTitle` to keep final and pre-subtitle-break words capitalized (e.g., `Journal A`, `Journal A: Marine Science`) while keeping mid-title articles lowercase, and updated `joinTokensAPA` title-case mode so trailing/pre-subtitle-break single letters in no-author in-text titles (e.g., `Study A`) are not lowercased.
- **CLI metadata:**
  - Updated `camp-cite-cli --version` to `0.3.1`.

## 0.3.0 - 2026-12-29

### Added

- **APA 7th edition kernel (`CampCite.APA7`) and multi-style wire dispatch:**
  - Added the sibling `CampCite.APA7` compartment covering Chapters 8–11 formatting, sorting, disambiguation, September 2025 generative AI guidance, and international legal citation adaptations (U.S., UK, HK, CN, AU, EU, CA), keeping `CampCite.CTR13` and `CampCite.APA7` strictly isolated inside the 5-compartment DAG.
  - Added multi-style `"style": "apa7"` dispatch in `CampCite.Export.WireDispatch` while preserving full `schemaVersion: 1` backward compatibility for CTR 13th requests when `"style"` is omitted.
  - Added `contracts/apa7-wire-schema.json`, `contracts/apa7-traceability.json` (with `--strict-freeze` gate parity), `Tests/APAGoldenVectors.json`, and Lean proof modules (`SortOrder`, `Totality`, `Disambiguation`, `Ch10a_Examples`, `Ch10b_Examples`, `Ch11_Examples`, `WireAPA7Proofs`).

### Fixed

- **APA 7th formatting, disambiguation, legal, and audit hardening:**
  - Normalized `Vol.`, `Article`, `Edition`, `Version`, supplement, report number, bracketed descriptor/genre deduplication (including `[Image attached] [Post]`), trailing punctuation on creatorless in-text titles, and trailing-dot-insensitive `sameEntity` publisher omission.
  - Fixed `hasEtAl` and `originalDate` non-collision keys, `21+` editor/translator truncation (`19 + ", ... " + last`), duplicate-ID diagnostic safety without BST shadowing, shared arXiv `/abs/` and `/pdf/` validation between `Audit` and `Ch10_Preprints`, straight double-quote spacing parity between `FormatText` and `Core.Title`, and `DateStatus` season parsing reuse.
  - Hardened Chapter 11 legal year extraction (preventing section numbers such as `42 U.S.C. § 1983` from fabricating years), word-bounded legal locators, and full dates on unreported court decisions.
- **Core URL, Unicode, collation, and CLI amplification hardening:**
  - Enforced strict TCP port bounds (`1`–`65535`, no leading zeros), bracketed IPv6 syntax checks, and ASCII DNS label hyphen rules in `CampCite.Core.CleanText`.
  - Rejected invisible/format code points (including `U+00AD`, `U+034F`, `U+180E`, `U+2065`, `U+FFF9`–`U+FFFB`, and `U+E0080`–`U+E0FFF`), treated blank-like code points (`U+2800`, `U+3164`, standalone `U+200C`/`U+200D`) as blank while preserving emoji ZWJ/VS16 sequences, and restricted unsupported APA section codes to syntactically valid `10.<digits>`/`11.<digits>` forms.
  - Tightened Unicode quote/hyphen/ligature collation folding and aligned pre-render UTF-8 output estimation (including shared emoji/keycap split estimation from `Ch10_SocialWeb`, escaping, bibliography size, `shortTitle`, and unknown-ID echo weight) to reject output amplification before rendering.
- **CLI metadata:**
  - Updated `camp-cite-cli --version` to `0.3.0`.

## 0.2.0 - 2026-12-29

### Added

- **Generational name suffixes (`Person.suffix`):**
  - Added optional `suffix : Option CleanText := none` on `Person` (e.g. `Jr.`, `Sr.`, `II`, `III`, `IV`), rendered in reference-list entries (`King, M.L., Jr.`, `Brown, A., III`, `Smith, Jr.`, `Beethoven, L. van, Jr.`) and initials-first editor clauses (`Edited by J. Smith, Jr.`), normalized when blank/whitespace, and omitted in in-text citations (`(King and Doe, 2024)`).
  - Extended `CampCite.Export.WireCore` JSON encode/decode and `WireCoreProofs` round-trip proofs while preserving full `schemaVersion: 1` (`v0.1.1`) backward compatibility when `"suffix"` is omitted.
- **Document-level `forceAccessedWithDoi` toggle:**
  - Added optional `forceAccessedWithDoi : Bool := false` on `CitationDocument` and the `schemaVersion: 1` wire contract (`contracts/ctr13-wire-schema.json`, `CampCite.Export.WireCodec`, `WireProofs`).
  - When `true`, `CampCite.CTR13.Reference.applyForceAccessedWithDoi` appends `(Accessed: ...)` after `.doi` segments when `accessedDate` is present without duplicating an already-emitted accessed date (such as `G2.2` in-press records), and `CampCite.CTR13.Audit.diagnoseRecord` emits `MISSING_ACCESSED_DATE` (warning by default, or error / `needs_input` when `strictAccessedDate: true`) when `accessedDate` is absent.
  - Added Lean proofs covering `Person.suffix` and `forceAccessedWithDoi` rendering, deduplication, diagnostics, and wire round-trips, plus synthetic golden CLI vectors in `contracts/ctr13-wire-schema.json`, `Tests/CoreGoldenVectors.json`, `Tests/HardeningWire.lean`, and `Tests/HardeningInText.lean`.
- **CLI metadata:**
  - Updated `camp-cite-cli --version` to `0.2.0`.

## 0.1.1 - 2026-12-28

### Fixed

- **Wire parser, CLI bounds & security hardening:**
  - Replaced quadratic JSON parsing, sorting, and disambiguation paths with linear/merge-sort/BST algorithms (300-reference bibliographies and 50 same-author clusters complete in ~10–15 ms instead of timing out).
  - Eliminated a non-tail-recursive C stack-overflow crash on long multi-author records, closed output-amplification bypasses (including duplicate-ID BST shadowing), escaped terminal/BiDi control characters in `stderr` JSON errors, tightened URL/DOI host/authority/port validation, rejected invisible Unicode format characters and invalid calendar dates, and accepted valid UTF-16 JSON emoji surrogate pairs.
- **CTR 13th formatting, disambiguation & sorting accuracy:**
  - Prevented all 24 `explicitly_unsupported` sections from leaking into in-text citations.
  - Normalized blank/whitespace optional fields and trailing punctuation across all 176 implemented sections, fixed edited-book chapter locator drops and `2nd edn..`, removed bare `[]` format tags, fixed `G10.3a`/`G10.3b` empty-container punctuation, aligned creatorless part-work in-text quoting across 49 sections, and omitted duplicated publication years in-text for `G10.5`–`G10.9` Acts and Statutory Instruments when already embedded in the title.
  - Fixed `published` vs. `advance_online` same-year disambiguation, spaced suffixes on `no date`/`in press`/`forthcoming`, `a`/`b` ordering on multi-author `et al.` and `cited in` works, corporate `shortName` introduction and subsequent abbreviation, compound/apostrophe/ligature collation (`O'Brien`, `Groß`), demoted dropping-particle in-text omission (`G1.8`), and empty-creator / empty-cluster / invalid-locator diagnostics.
- **Metadata & regression coverage:**
  - Updated `camp-cite-cli --version` to `0.1.1`, refreshed stale Stage 2 metadata in `contracts/ctr13-wire-schema.json` and `contracts/ctr13-traceability.json`, and added Lean hardening tests (`Tests/HardeningWire.lean`, `Tests/HardeningSections.lean`, `Tests/HardeningInText.lean`) plus a CLI performance regression check (`scripts/tests/test_perf_bounds.py`).

## 0.1.0 - 2026-12-28

### Added

- **Stage 3 — Full `G1`–`G33` formalization & release hardening:**
  - Implemented and proved all 176 Section G leaf source types across `CampCite/CTR13/Sections/G01_Books.lean` through `G33_AI.lean`, with 24 finalized `explicitlyUnsupported` constructors proved to return `refused` diagnostics (`UNSUPPORTED_SECTION`) rather than silently falling back.
  - Machine-checked 5,578 compiled Lean 4 theorems (429 source-level `theorem` declarations) across 109 modules (`Totality`, `SortOrder`, `Disambiguation`, `Invariants`, `G01_Examples`–`G33_Examples`, `WireProofs`, `WireNonInterference`) within `{propext, Quot.sound, Classical.choice}` and zero escape hatches.
  - Verified 231/231 pass on the separate local maintainer verbatim handbook oracle (`local-oracle/`, gitignored and refused in CI).
  - Added `THREAT-MODEL.md` documenting principals, assets, trust boundaries, bounded JSON wire limits, Lean TCB & Link 1/Link 2 honesty, supply-chain hash-pinning, copyright/IP hygiene, and private-to-public handoff.
  - Added Gate 10 (`scripts/check_release_version.py`), untracked `0600` `.git/gate-stamp.json` generation in `scripts/run_gates.py`, annotated-tag release helper (`scripts/tag_release.py`), negative release gate tests (`scripts/tests/test_release_gates.py`), and manual 3-platform hash-pinned draft release workflow (`.github/workflows/release.yml` for Apple Silicon macOS `arm64`, Linux `x64`, and Windows `x64`).
- **Stage 2 — Full traceability audit & interface freeze:**
  - Completed full Sections E, F, and `G1`–`G33` traceability ledger (`contracts/ctr13-traceability.json`) with 200 frozen nested `CTRSection` constructors (176 implemented leaves + 24 `explicitlyUnsupported`), Gate 9 (`scripts/check_traceability.py` including `--strict-freeze`), and complete bounded wire JSON round-trip proofs (`JsonLeafProofs`, `JsonProofs`, `WireCoreProofs`, `WireProofs`).
- **Stage 1 — Vertical slice:**
  - Pure `CampCite.Core` data model (`CleanText`, `StyledText`, `NormalizedUrl`, `WorkTitle`/`ContainerTitle`, `Contributor`, `PartialDate`/`DateStatus`, algebraic `Locator`, `DocumentPlan`), `CampCite.CTR13` kernel (`planDocument`, Sections E & F core, `G1.1`–`G1.16` Books, `G2.1`–`G2.2` Journals), total bounded `CampCite.Export` JSON codec and `WireNonInterference`, and bounded stdin/stdout `camp-cite-cli`.
  - Canonical wire contract (`contracts/ctr13-wire-schema.json`), Gate 8 (`scripts/check_wire_contract.py`), local-only redacted oracle runner (`scripts/run_local_oracle.py`), `@[csimp]` + narrowed `ctorIdx._impl` checks in `Tools/AuditAxioms.lean`, and expanded negative gate self-tests.
- **Stage 0 — Repository scaffolding & governance:**
  - Apache-2.0 `LICENSE`, pinned Lean 4 toolchain (`lean-toolchain` -> `v4.37.1`), strict `lakefile.toml` options (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`), 4-compartment `CampCite` skeleton, offline `Tools.AuditAxioms`, `Tests.Smoke`, self-explaining Gates 1–7, `.githooks/pre-push`, slim governance docs, and Linux-only SHA/hash-pinned CI (`.github/workflows/ci.yml`).
