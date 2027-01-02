# Architecture

`camp-cite-lean` is the formally verified multi-style referencing kernel upstream of `essay-writer`. It formalizes *Cite Them Right* ("CTR", 13th ed., 2025) across Sections E, F, and G (`G1`-`G33`), APA 7th Edition (Ch. 8–11), UNSW Australian Harvard (`harvard_au`), and IEEE (*IEEE Reference Guide*, V 3.28.2025, Sections I–III / `II.A`–`II.T`) in Lean 4.

## Two-Problem Boundary

| Boundary | Problem 1: `camp-cite-lean` (proved) | Problem 2: `essay-writer` (`camp_cite`) |
| :--- | :--- | :--- |
| **Responsibility** | Pure deterministic document-level referencing kernel (`CitationDocument` -> `DocumentPlan`) and structural CTR 13th lints. | PDF/DOI/API extraction, raw-text parsing, NLP casing helpers, **Unicode NFC normalization**, `.docx` OpenXML I/O, MCP tools, and packaging. |
| **Inputs** | Clean, NFC-normalized typed records (`CleanText`, `TitleToken`, `Contributor`, `PartialDate`, `Locator`, `CitationCluster`). | Unstructured text, PDFs, `.docx` files, API JSON, user forms. |
| **Verification** | Machine-checked Lean 4 proofs, internal Section E/F/G traceability ledger, synthetic end-to-end JSON golden CLI vectors, and local maintainer verbatim oracle. | Empirical unit, property, integration, and fuzz tests. |

## Compartment DAG (4 Isolated Style Siblings)

Dependencies flow strictly downward from `CLI` to `Core`, with `CTR13`, `APA7`, `HarvardAU`, and `IEEE` as strictly isolated sibling compartments (zero cross-imports among style siblings):

```text
CampCite.CLI      (bounded stdin/stdout IO allowed; zero Lean.*)
    |
    v
CampCite.Export   (total bounded JSON codecs & dispatch; zero IO; zero Lean.*)
    |
    +----------------+----------------+----------------+
    v                v                v                v
CampCite.CTR13   CampCite.APA7   CampCite.HarvardAU   CampCite.IEEE  (style rules & proofs; zero IO; zero Lean.*; zero cross-imports)
    |                |                |                |
    +----------------+----------------+----------------+
                             v
CampCite.Core     (data model, MergeSort/BST, Ordering, FormatNormalize; zero IO; zero Lean.*)
```

`Tools.AuditAxioms` runs offline in dev/CI only to inspect compiled environments and is never linked into shipping binaries.

- `CampCite.Core`, `CampCite.CTR13`, `CampCite.APA7`, `CampCite.HarvardAU`, `CampCite.IEEE`, and `CampCite.Export` may import only `Init` and transitively pure modules from an allowlisted `Std.Data.*` set (zero external Lake packages, zero `Lean.*`, zero IO).
- `CampCite.CLI` is the only compartment permitted `IO` and remains free of `Lean.*`.
- No `Lean.Data.Json` or `import Lean` is permitted inside `CampCite/`.

## Design Policy

- **Nested section enums:** `CTRSection` nests by top-level Section G group (`G01`-`G33`) so each group's formatter, wire codec, and proofs stay modular.
- **Explicit unsupported handling:** Per §9 recommended default, `explicitlyUnsupported` constructors are allowed in design so ultra-niche TOC entries return a proved `refused` diagnostic rather than silently falling back. The final cut is made at the end of Stage 2.
- **Private-to-public handoff (deferred to Stage 4):** Stages 0-3 run in a private repository (`4zhmv6zvj2-afk/camp-cite-lean`) with zero wiring into `essay-writer`.

## Trusted Computing Base (TCB)

Referencing compliance rests on two explicit links:

1. **Link 1 (Handbook -> Lean spec):** Lean cannot read English prose. Completeness and fidelity to *Cite Them Right* (13th ed.) are established by the Section E/F/G traceability ledger, independent review, and local verbatim handbook oracle.
2. **Link 2 (Lean spec -> Executing engine):** Machine-checked by Lean 4's kernel over all bounded structured documents, assuming the Lean 4 kernel, compiler/runtime (or Stage 4 verified-IR interpreter), and Problem 2 caller preconditions (notably Unicode NFC normalization and structured extraction).
