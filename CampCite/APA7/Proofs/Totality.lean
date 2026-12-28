import CampCite.APA7.Plan

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

theorem renderBibliography_only_included (rs : List APARecord)
    (e : RenderedEntry) (he : e ∈ renderBibliography rs) :
    ∃ r ∈ rs, r.id = e.recordId ∧ includeInBibliography r = true := by
  unfold renderBibliography renderBibliographyFast at he
  rw [List.mem_map] at he
  rcases he with ⟨⟨_, r⟩, hrMem, hrEq⟩
  rw [mem_mergeSort, List.mem_map] at hrMem
  rcases hrMem with ⟨r', hr'Mem, hr'Eq⟩
  rw [List.mem_filter] at hr'Mem
  cases hr'Eq
  exact ⟨r, hr'Mem.1, congrArg RenderedEntry.recordId hrEq, hr'Mem.2⟩

theorem planDocument_clusters_allClean (doc : APADocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true := by
  rw [List.all_eq_true]
  intro c _
  exact StyledText.allClean_of_runs c.content

theorem planDocument_bib_allClean (doc : APADocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  rw [List.all_eq_true]
  intro e _
  exact StyledText.allClean_of_runs e.content

theorem planDocument_bib_normalized (doc : APADocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : (doc.records.map stripStaticAccessed).any (fun r => r.apaSection.isUnsupported) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, renderBibliographyFast, List.all_map]
    rw [List.all_eq_true]
    intro p _
    exact StyledText.normalize_isNormalized _

theorem explicitlyUnsupported_excluded (r : APARecord)
    (h : r.apaSection.isUnsupported = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, h]

theorem inTextOnly_excluded (r : APARecord) (h : r.inTextOnly = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, h]

theorem explicitlyUnsupported_format_empty (r : APARecord) (suf : Option Char)
    (h : r.apaSection.isUnsupported = true) :
    formatReferenceSegments r suf = [] := by
  simp [formatReferenceSegments, h]

private theorem stripStaticAccessed_apaSection (r : APARecord) :
    (stripStaticAccessed r).apaSection = r.apaSection := by
  unfold stripStaticAccessed
  cases r.isDynamicWeb <;> rfl

theorem explicitlyUnsupported_yields_refused (doc : APADocument) (r : APARecord)
    (hMem : r ∈ doc.records) (hUnsup : r.apaSection.isUnsupported = true) :
    (planDocument doc).verdict = .refused := by
  unfold planDocument Audit.computeVerdict
  have hAny : (doc.records.map stripStaticAccessed).any (fun x => x.apaSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨stripStaticAccessed r, List.mem_map_of_mem hMem, by rw [stripStaticAccessed_apaSection]; exact hUnsup⟩
  simp [hAny]

theorem explicitlyUnsupported_clusters_empty (doc : APADocument) (r : APARecord)
    (hMem : r ∈ doc.records) (hUnsup : r.apaSection.isUnsupported = true) :
    (planDocument doc).renderedClusters = [] := by
  unfold planDocument
  have hAny : (doc.records.map stripStaticAccessed).any (fun x => x.apaSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨stripStaticAccessed r, List.mem_map_of_mem hMem, by rw [stripStaticAccessed_apaSection]; exact hUnsup⟩
  simp [hAny]

theorem explicitlyUnsupported_bib_empty (doc : APADocument) (r : APARecord)
    (hMem : r ∈ doc.records) (hUnsup : r.apaSection.isUnsupported = true) :
    (planDocument doc).bibliography = [] := by
  unfold planDocument
  have hAny : (doc.records.map stripStaticAccessed).any (fun x => x.apaSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨stripStaticAccessed r, List.mem_map_of_mem hMem, by rw [stripStaticAccessed_apaSection]; exact hUnsup⟩
  simp [hAny]

theorem explicitlyUnsupported_emits_diagnostic (r : APARecord)
    (h : r.apaSection.isUnsupported = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = FormatCommon.ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

theorem availabilitySegments_ignores_accessedDate_when_not_dynamic
    (doi url : Option NormalizedUrl) (a1 a2 : Option PartialDate) :
    FormatCommon.availabilitySegments doi url a1 false =
    FormatCommon.availabilitySegments doi url a2 false := by
  cases doi <;> cases url <;> rfl

theorem formatReferenceSegments_ignores_accessedDate_when_not_dynamic
    (r : APARecord) (hNotDyn : r.isDynamicWeb = false) (a1 a2 : Option PartialDate)
    (suf : Option Char) :
    formatReferenceSegments { r with accessedDate := a1 } suf =
    formatReferenceSegments { r with accessedDate := a2 } suf := by
  unfold formatReferenceSegments FormatNormalize.normalizeRecord FormatNormalize.normalizeOptionalFields
  cases hSec : r.apaSection with
  | explicitlyUnsupported _ => simp [APASection.isUnsupported]
  | ch10_1_journal =>
    simp [APASection.isUnsupported, Ch10_Periodicals.format, Ch10_Periodicals.titleBlock,
      Ch10_Periodicals.sourceBlock, hNotDyn]
    exact availabilitySegments_ignores_accessedDate_when_not_dynamic _ _ _ _
  | ch10_2_book =>
    simp [APASection.isUnsupported, Ch10_Books.format, Ch10_Books.titleAndMetaSegs,
      Ch10_Books.bookParenthetical, Ch10_Books.effectivePublisher, hNotDyn]
    exact availabilitySegments_ignores_accessedDate_when_not_dynamic _ _ _ _

theorem diagnoseRecord_ignores_accessedDate_when_not_dynamic
    (r : APARecord) (hNotDyn : r.isDynamicWeb = false) (a1 a2 : Option PartialDate) :
    Audit.diagnoseRecord { r with accessedDate := a1 } =
    Audit.diagnoseRecord { r with accessedDate := a2 } := by
  unfold Audit.diagnoseRecord FormatNormalize.normalizeOptionalFields
  cases hSec : r.apaSection with
  | explicitlyUnsupported _ => simp [APASection.isUnsupported, Audit.unsupportedDiagnostic]
  | ch10_1_journal =>
    simp [APASection.isUnsupported, Ch10_Periodicals.diagnose, Audit.commonRecordDiags, hNotDyn]
  | ch10_2_book =>
    simp [APASection.isUnsupported, Ch10_Books.diagnose, Audit.commonRecordDiags, hNotDyn]

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def recJournal10_1 : APARecord :=
  { id := c "j1"
    apaSection := .ch10_1_journal
    creators :=
      [.person { surname := c "Patel", initials := c "R. K." },
       .person { surname := c "Chen", initials := c "L." }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "Models"),
                          .punct (c ":"), .plainWord (c "A"), .plainWord (c "Review")] }
    containerTitle := some { text := c "Journal of Marine Science" }
    volume := some (c "14")
    issue := some (c "2")
    locator := some (.numericRange 45 62)
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jms.2024.45") }

private def recBook10_2 : APARecord :=
  { id := c "b1"
    apaSection := .ch10_2_book
    creators := [.person { surname := c "Avery", initials := c "M." }]
    editors := [.person { surname := c "Nolan", initials := c "E." }]
    translators := [.person { surname := c "Silva", initials := c "T." }]
    date := .published { year := 2023 }
    originalDate := some { year := 1920 }
    title := { tokens := [.plainWord (c "Foundations"), .plainWord (c "of"), .plainWord (c "Acoustics")] }
    edition := some (c "2nd ed.")
    volume := some (c "2")
    publisher := some (c "Northbridge Press") }

theorem apa_10_1_journal_example :
    (renderReference recJournal10_1 none).plainChars =
    ch ["Patel, R. K., & Chen, L. (2024). ", "Coastal models: A review. ",
        "Journal of Marine Science, 14(2), ", "45–62. ",
        "https://doi.org/10.5555/", "example.jms.2024.45"] := by decide

theorem apa_10_2_book_example :
    (renderReference recBook10_2 none).plainChars =
    ch ["Avery, M. (2023). ", "Foundations of acoustics ",
        "(E. Nolan, Ed.; T. Silva, Trans.; ", "2nd ed., Vol. 2). ",
        "Northbridge Press. ", "(Original work published 1920)"] := by decide

theorem apa_period_inside_quote :
    (FormatCommon.appendPeriodSafe (c "A study of \"waves\"")).chars =
    ch ["A study of \"waves.\""] := rfl

theorem apa_21_author_ellipsis :
    (FormatCommon.joinRefAuthorsAPA
      ((List.range 21).map (fun i => CleanText.append (c "A") (CleanText.ofNat (i + 1))))).chars =
    ch ["A1, A2, A3, A4, A5, A6, A7, ", "A8, A9, A10, A11, A12, A13, ",
        "A14, A15, A16, A17, A18, A19, ", "... A21"] := rfl

end CampCite.APA7.Proofs
