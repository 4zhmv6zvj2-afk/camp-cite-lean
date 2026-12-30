import CampCite.APA7.Plan

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

theorem renderBibliography_only_included (rs : List APARecord)
    (e : RenderedEntry) (he : e ∈ renderBibliography rs) :
    ∃ r ∈ rs, r.id = e.recordId ∧ includeInBibliography r = true := by
  unfold renderBibliography renderBibliographyFast sortRecords at he
  rw [List.mem_map] at he
  rcases he with ⟨r, hrMem, hrEq⟩
  rw [mem_mergeSort, List.mem_filter] at hrMem
  exact ⟨r, hrMem.1, congrArg RenderedEntry.recordId hrEq, hrMem.2⟩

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
  simp [includeInBibliography, isExcludedFromIndex, h]

theorem inTextOnly_excluded (r : APARecord) (h : r.inTextOnly = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, isExcludedFromIndex, h]

theorem secondaryOnly_excluded (r : APARecord) (h : r.secondaryOnly = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, isExcludedFromIndex, h]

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
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

def allNamedAPASections : List APASection :=
  [.ch10_1_journal, .ch10_1_magazine, .ch10_1_newspaper, .ch10_1_blog,
   .ch10_2_book, .ch10_2_reference_work, .ch10_3_chapter,
   .ch10_4_report, .ch10_4_standard, .ch10_4_press_release,
   .ch10_5_proceedings, .ch10_5_presentation,
   .ch10_6_published, .ch10_6_unpublished,
   .ch10_7_review, .ch10_8_preprint, .ch10_8_manuscript,
   .ch10_9_dataset, .ch10_10_software, .ch10_10_app,
   .ch10_10_ai_chat, .ch10_10_ai_tool, .ch10_11_test_scale,
   .ch10_12_film, .ch10_12_tv_episode,
   .ch10_13_music, .ch10_13_podcast, .ch10_13_podcast_episode,
   .ch10_14_video, .ch10_15_social, .ch10_16_webpage, .ch09_other,
   .ch11_4_case, .ch11_5_legislation, .ch11_6_constitutions,
   .ch11_7_admin_reg, .ch11_8_leg_history]

theorem all_named_sections_supported :
    allNamedAPASections.length = 37 ∧
    allNamedAPASections.all (fun s => !s.isUnsupported) = true := ⟨rfl, rfl⟩

theorem isUnsupported_iff_explicitlyUnsupported (s : APASection) :
    s.isUnsupported = true ↔ ∃ sid, s = .explicitlyUnsupported sid := by
  cases s <;> simp [APASection.isUnsupported]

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
  have h1 : { r with accessedDate := a1 } = { { r with isDynamicWeb := false } with accessedDate := a1 } := by
    cases r; simp_all
  have h2 : { r with accessedDate := a2 } = { { r with isDynamicWeb := false } with accessedDate := a2 } := by
    cases r; simp_all
  rw [h1, h2]
  unfold formatReferenceSegments FormatNormalize.normalizeRecord FormatNormalize.normalizeOptionalFields
  cases r.apaSection <;>
    simp only [APASection.isUnsupported, Bool.false_eq_true, ↓reduceIte,
      Ch10_Periodicals.formatJournal, Ch10_Periodicals.formatMagazine,
      Ch10_Periodicals.formatNewspaper, Ch10_Periodicals.formatBlog,
      Ch10_Books.formatBook, Ch10_Books.formatReferenceWork,
      Ch10_Chapters.format,
      Ch10_Reports.formatReport, Ch10_Reports.formatStandard, Ch10_Reports.formatPressRelease,
      Ch10_Conferences.formatProceedings, Ch10_Conferences.formatPresentation,
      Ch10_Theses.formatPublished, Ch10_Theses.formatUnpublished,
      Ch10_Preprints.formatReview, Ch10_Preprints.formatPreprint, Ch10_Preprints.formatManuscript,
      Ch10_DataSoftware.formatDataset, Ch10_DataSoftware.formatSoftware,
      Ch10_DataSoftware.formatApp, Ch10_DataSoftware.formatAiChat, Ch10_DataSoftware.formatAiTool,
      Ch10_DataSoftware.formatTestScale,
      Ch10_Audiovisual.formatFilm, Ch10_Audiovisual.formatTvEpisode,
      Ch10_Audiovisual.formatMusic,
      Ch10_Audiovisual.formatPodcast, Ch10_Audiovisual.formatPodcastEpisode,
      Ch10_Audiovisual.formatVideo,
      Ch10_SocialWeb.formatSocial, Ch10_SocialWeb.formatWebpage, Ch10_SocialWeb.formatOther,
      Ch11_Legal.formatCase, Ch11_Legal.formatLegislation,
      Ch11_Legal.formatConstitution, Ch11_Legal.formatAdminReg, Ch11_Legal.formatLegHistory]
  all_goals first | rfl | (cases r.doi <;> cases r.url <;> rfl)

theorem diagnoseRecord_ignores_accessedDate_when_not_dynamic
    (r : APARecord) (hNotDyn : r.isDynamicWeb = false) (a1 a2 : Option PartialDate) :
    Audit.diagnoseRecord { r with accessedDate := a1 } =
    Audit.diagnoseRecord { r with accessedDate := a2 } := by
  unfold Audit.diagnoseRecord Audit.diagnoseSection FormatNormalize.normalizeOptionalFields
  cases hSec : r.apaSection <;>
    simp only [APASection.isUnsupported, Bool.false_eq_true, ↓reduceIte, hNotDyn,
      Audit.unsupportedDiagnostic, Audit.commonRecordDiags, Audit.rawFieldDiags,
      Ch10_Periodicals.diagnoseJournal, Ch10_Periodicals.diagnosePeriodical,
      Ch10_Books.diagnose, Ch10_Chapters.diagnose, Ch10_Reports.diagnose,
      Ch10_Conferences.diagnose, Ch10_Theses.diagnose, Ch10_Preprints.diagnose,
      Ch10_DataSoftware.diagnose, Ch10_Audiovisual.diagnose,
      Ch10_SocialWeb.diagnoseSocial, Ch10_SocialWeb.diagnoseWebOrOther,
      Ch11_Legal.diagnoseCase, Ch11_Legal.diagnoseLegislation,
      Ch11_Legal.diagnoseConstitution, Ch11_Legal.diagnoseAdminReg,
      Ch11_Legal.diagnoseLegHistory]

theorem apa_period_inside_quote :
    (FormatCommon.appendPeriodSafe (cleanLit "A study of \"waves\"")).chars =
    joinChars ["A study of \"waves.\""] := rfl

theorem apa_21_author_ellipsis :
    (FormatCommon.joinRefAuthorsAPA
      ((List.range 21).map (fun i => CleanText.append (cleanLit "A") (CleanText.ofNat (i + 1))))).chars =
    joinChars ["A1, A2, A3, A4, A5, A6, A7, ", "A8, A9, A10, A11, A12, A13, ",
        "A14, A15, A16, A17, A18, A19, ", "... A21"] := rfl

theorem apa_trailing_delim_dot_stripped :
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry,.")).chars =
      joinChars ["Coastal Ministry"] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry;.")).chars =
      joinChars ["Coastal Ministry"] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry:.")).chars =
      joinChars ["Coastal Ministry"] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry, .")).chars =
      joinChars ["Coastal Ministry"] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry,:")).chars =
      joinChars ["Coastal Ministry"] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry; ")).chars =
      joinChars ["Coastal Ministry"] := by decide

theorem apa_trailing_abbrev_dot_preserved :
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry Ltd.")).chars =
      joinChars ["Coastal Ministry Ltd."] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry Ltd..")).chars =
      joinChars ["Coastal Ministry Ltd."] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "Coastal Ministry Ltd.,.")).chars =
      joinChars ["Coastal Ministry Ltd."] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "U.S.")).chars =
      joinChars ["U.S."] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "U.S.,.")).chars =
      joinChars ["U.S."] ∧
    (FormatCommon.stripTrailingCommasAndCollapseDots (cleanLit "J.,.")).chars =
      joinChars ["J."] := by decide

theorem apa_terminal_punct_collapse_and_append :
    (FormatCommon.appendPeriodSafe (cleanLit "Seawall Press.")).chars =
      joinChars ["Seawall Press."] ∧
    (FormatCommon.appendPeriodSafe (cleanLit "Seawall Press..")).chars =
      joinChars ["Seawall Press."] ∧
    (FormatCommon.appendPeriodSafe (cleanLit "Seawall Press,.")).chars =
      joinChars ["Seawall Press."] ∧
    (FormatCommon.appendPeriodSafe (cleanLit "\"Quote,.\"")).chars =
      joinChars ["\"Quote.\""] ∧
    (FormatCommon.collapseTerminalPunctClean (cleanLit "What?.")).chars =
      joinChars ["What?"] ∧
    (FormatCommon.collapseTerminalPunctClean (cleanLit "What.?")).chars =
      joinChars ["What.?"] ∧
    (FormatCommon.collapseTerminalPunctClean (cleanLit "Stop!.")).chars =
      joinChars ["Stop!"] ∧
    (FormatCommon.collapseTerminalPunctClean (cleanLit "Stop.!")).chars =
      joinChars ["Stop.!"] := by decide

end CampCite.APA7.Proofs
