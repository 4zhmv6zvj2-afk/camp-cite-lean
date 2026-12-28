import CampCite.CTR13.Plan

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13

theorem renderBibliography_only_included (listAll : Bool) (rs : List CTRRecord)
    (clusters : List CitationCluster)
    (e : RenderedEntry) (he : e ∈ renderBibliography listAll rs clusters) :
    ∃ r ∈ rs, r.id = e.recordId ∧ includeInBibliography r = true := by
  unfold renderBibliography renderBibliographyFast at he
  rw [List.mem_map] at he
  rcases he with ⟨⟨_, _, r⟩, hrMem, hrEq⟩
  rw [mem_mergeSort, List.mem_map] at hrMem
  rcases hrMem with ⟨r', hr'Mem, hr'Eq⟩
  rw [List.mem_filter] at hr'Mem
  cases hr'Eq
  exact ⟨r, hr'Mem.1, congrArg RenderedEntry.recordId hrEq, hr'Mem.2⟩

theorem explicitlyUnsupported_excluded (r : CTRRecord)
    (h : r.ctrSection.isUnsupported = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, h]

theorem explicitlyUnsupported_format_empty (listAll : Bool) (r : CTRRecord)
    (suf : Option Char) (h : r.ctrSection.isUnsupported = true) :
    formatReferenceSegments listAll r suf = [] := by
  simp [formatReferenceSegments, h]

theorem explicitlyUnsupported_yields_refused (doc : CitationDocument) (r : CTRRecord)
    (hMem : r ∈ doc.records) (hUnsup : r.ctrSection.isUnsupported = true) :
    (planDocument doc).verdict = .refused := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.ctrSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hUnsup⟩
  simp [hAny]

/-- When any record is unsupported, `planDocument` suppresses all in-text cluster output. -/
theorem explicitlyUnsupported_clusters_empty (doc : CitationDocument) (r : CTRRecord)
    (hMem : r ∈ doc.records) (hUnsup : r.ctrSection.isUnsupported = true) :
    (planDocument doc).renderedClusters = [] := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.ctrSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hUnsup⟩
  simp [hAny]

/-- When any record is unsupported, `planDocument` suppresses all bibliography output. -/
theorem explicitlyUnsupported_bib_empty (doc : CitationDocument) (r : CTRRecord)
    (hMem : r ∈ doc.records) (hUnsup : r.ctrSection.isUnsupported = true) :
    (planDocument doc).bibliography = [] := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.ctrSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hUnsup⟩
  simp [hAny]

theorem explicitlyUnsupported_emits_diagnostic (strict : Bool) (r : CTRRecord)
    (h : r.ctrSection.isUnsupported = true) :
    ∃ d ∈ Audit.diagnoseRecord strict r,
      d.severity = .error ∧ d.code = FormatCommon.ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

/-- All 24 finalized Stage 2 explicitly unsupported CTR 13th constructors are marked unsupported. -/
def allUnsupportedConstructors : List CTRSection :=
  [.g15, .g19 .g19_13a, .g19 .g19_13b, .g19 .g19_14, .g19 .g19_15, .g19 .g19_16,
   .g19 .g19_16a, .g19 .g19_17, .g19 .g19_18, .g19 .g19_19, .g19 .g19_22, .g19 .g19_23,
   .g19 .g19_24, .g19 .g19_25, .g20 .g20_5, .g25 .g25_4, .g25 .g25_5, .g27 .g27_root,
   .g27 .g27_1, .g27 .g27_2, .g27 .g27_3, .g27 .g27_4, .g27 .g27_5, .g28 .g28_4]

theorem all_24_unsupported_ctors_marked :
    allUnsupportedConstructors.length = 24 ∧
    allUnsupportedConstructors.all CTRSection.isUnsupported = true := ⟨rfl, rfl⟩

/-- Approved CTR 13th policy: G1.12, G32, and G33.1 remain included in References. -/
theorem g1_12_included_in_bib (r : CTRRecord)
    (hSec : r.ctrSection = .g01 .g1_12) (hNotInText : r.inTextOnly = false) :
    includeInBibliography r = true := by
  simp [includeInBibliography, hSec, hNotInText, CTRSection.isUnsupported]

theorem g32_included_in_bib (r : CTRRecord)
    (hSec : r.ctrSection = .g32) (hNotInText : r.inTextOnly = false) :
    includeInBibliography r = true := by
  simp [includeInBibliography, hSec, hNotInText, CTRSection.isUnsupported]

theorem g33_1_included_in_bib (r : CTRRecord)
    (hSec : r.ctrSection = .g33 .g33_1) (hNotInText : r.inTextOnly = false) :
    includeInBibliography r = true := by
  simp [includeInBibliography, hSec, hNotInText, CTRSection.isUnsupported]

theorem missing_title_emits_error_g01 (strict : Bool) (sub : G01Sub) (r : CTRRecord)
    (hSec : r.ctrSection = .g01 sub) (hEmp : r.title.isEmpty = true) :
    ∃ d ∈ Audit.diagnoseRecord strict r,
      d.severity = .error ∧ d.code = FormatCommon.ct "MISSING_TITLE" := by
  simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields, Sections.G01.diagnose,
    hSec, hEmp, CTRSection.isUnsupported]

theorem missing_title_emits_error_g02 (strict : Bool) (r : CTRRecord)
    (hSec : r.ctrSection = .g02 .g2_1 ∨ r.ctrSection = .g02 .g2_2) (hEmp : r.title.isEmpty = true) :
    ∃ d ∈ Audit.diagnoseRecord strict r,
      d.severity = .error ∧ d.code = FormatCommon.ct "MISSING_TITLE" := by
  rcases hSec with h1 | h2
  . simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields, Sections.G02.diagnose,
      FormatCommon.missingDiag, h1, hEmp, CTRSection.isUnsupported]
  . simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields, Sections.G02.diagnose,
      FormatCommon.missingDiag, h2, hEmp, CTRSection.isUnsupported]

theorem missing_journal_emits_error_g02 (strict : Bool) (r : CTRRecord)
    (hSec : r.ctrSection = .g02 .g2_1 ∨ r.ctrSection = .g02 .g2_2) (hNone : r.containerTitle = none) :
    ∃ d ∈ Audit.diagnoseRecord strict r,
      d.severity = .error ∧ d.code = FormatCommon.ct "MISSING_JOURNAL_TITLE" := by
  refine ⟨{ code := FormatCommon.ct "MISSING_JOURNAL_TITLE"
            severity := .error
            recordId := some r.id
            message := FormatCommon.ct "Required journal title is missing." }, ?_, rfl, rfl⟩
  rcases hSec with h1 | h2
  . simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields,
      FormatNormalize.optTrimContainer, FormatCommon.isMissingContainer,
      FormatNormalize.isMissingContainer, Sections.G02.diagnose,
      FormatCommon.missingDiag, h1, hNone, CTRSection.isUnsupported]
  . simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields,
      FormatNormalize.optTrimContainer, FormatCommon.isMissingContainer,
      FormatNormalize.isMissingContainer, Sections.G02.diagnose,
      FormatCommon.missingDiag, h2, hNone, CTRSection.isUnsupported]

theorem missing_accessed_url_only_emits_diagnostic (strict : Bool) (sub : G01Sub)
    (r : CTRRecord) (u : NormalizedUrl)
    (hSec : r.ctrSection = .g01 sub) (hNoDoi : r.doi = none)
    (hUrl : r.url = some u) (hNoAcc : r.accessedDate = none) :
    ∃ d ∈ Audit.diagnoseRecord strict r,
      d.code = FormatCommon.ct "MISSING_ACCESSED_DATE" ∧
      d.severity = (if strict then Severity.error else Severity.warning) := by
  refine ⟨{ code := FormatCommon.ct "MISSING_ACCESSED_DATE"
            severity := if strict then Severity.error else Severity.warning
            recordId := some r.id
            message := FormatCommon.ct "Accessed date is recommended for URL-only or advance-online records." }, ?_, rfl, rfl⟩
  simp [Audit.diagnoseRecord, FormatNormalize.normalizeOptionalFields, hSec, hNoDoi, hUrl, hNoAcc, CTRSection.isUnsupported]

theorem diagnoseRecord_forceFalse_eq (strict : Bool) (r : CTRRecord) :
    Audit.diagnoseRecord strict r false = Audit.diagnoseRecord strict r := rfl

private theorem diagnoseCommon_force_doi_missing_accessed (strict : Bool) (reqAcc : Bool)
    (r : CTRRecord) (groupDiags : List Diagnostic) (u : NormalizedUrl)
    (hDoi : r.doi = some u) (hNoAcc : r.accessedDate = none) :
    { code := FormatCommon.ct "MISSING_ACCESSED_DATE"
      severity := if strict then Severity.error else Severity.warning
      recordId := some r.id
      message := FormatCommon.ct "Accessed date is recommended for URL-only or advance-online records." } ∈
    Audit.diagnoseCommon strict (true || reqAcc) r groupDiags := by
  simp [Audit.diagnoseCommon, hDoi, hNoAcc]

theorem forceAccessedWithDoi_missing_accessed_emits_diagnostic (strict : Bool)
    (r : CTRRecord) (u : NormalizedUrl)
    (hSupported : r.ctrSection.isUnsupported = false)
    (hDoi : r.doi = some u) (hNoAcc : r.accessedDate = none) :
    ∃ d ∈ Audit.diagnoseRecord strict r true,
      d.code = FormatCommon.ct "MISSING_ACCESSED_DATE" ∧
      d.severity = (if strict then Severity.error else Severity.warning) := by
  refine ⟨{ code := FormatCommon.ct "MISSING_ACCESSED_DATE"
            severity := if strict then Severity.error else Severity.warning
            recordId := some r.id
            message := FormatCommon.ct "Accessed date is recommended for URL-only or advance-online records." }, ?_, rfl, rfl⟩
  have hNormDoi : (FormatNormalize.normalizeOptionalFields r).doi = some u := hDoi
  have hNormAcc : (FormatNormalize.normalizeOptionalFields r).accessedDate = none := hNoAcc
  unfold Audit.diagnoseRecord
  simp only [hSupported, Bool.false_eq_true, ↓reduceIte]
  dsimp only [FormatNormalize.normalizeOptionalFields]
  cases hSec : r.ctrSection with
  | g15 => simp [hSec, CTRSection.isUnsupported] at hSupported
  | g27 sub => cases sub <;> simp [hSec, CTRSection.isUnsupported] at hSupported
  | explicitlyUnsupported _ => simp [hSec, CTRSection.isUnsupported] at hSupported
  | g07 sub =>
    cases sub <;> exact diagnoseCommon_force_doi_missing_accessed strict _ _ _ u hNormDoi hNormAcc
  | g10 sub =>
    cases sub <;> exact diagnoseCommon_force_doi_missing_accessed strict _ _ _ u hNormDoi hNormAcc
  | g19 sub =>
    cases sub <;> exact diagnoseCommon_force_doi_missing_accessed strict _ _ _ u hNormDoi hNormAcc
  | g22 sub =>
    cases sub <;> exact diagnoseCommon_force_doi_missing_accessed strict _ _ _ u hNormDoi hNormAcc
  | _ => exact diagnoseCommon_force_doi_missing_accessed strict _ _ _ u hNormDoi hNormAcc

end CampCite.CTR13.Proofs
