import CampCite.MLA9.Plan

namespace CampCite.MLA9.Proofs

open CampCite.Core
open CampCite.MLA9

theorem planDocument_clusters_allClean (doc : MLADocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true := by
  rw [List.all_eq_true]
  intro c _
  exact StyledText.allClean_of_runs c.content

theorem planDocument_bib_allClean (doc : MLADocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  rw [List.all_eq_true]
  intro e _
  exact StyledText.allClean_of_runs e.content

theorem planDocument_allClean (doc : MLADocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true ∧
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true :=
  ⟨planDocument_clusters_allClean doc, planDocument_bib_allClean doc⟩

theorem planDocument_bib_normalized (doc : MLADocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : (doc.records.map stripOfflineAccessed).any (fun r => r.mlaSection.isUnsupported) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, renderBibliography, List.all_map]
    rw [List.all_eq_true]
    intro p _
    exact StyledText.normalize_isNormalized _

theorem planDocument_clusters_normalized (doc : MLADocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.isNormalized c.content) = true := by
  unfold planDocument
  by_cases hRef : (doc.records.map stripOfflineAccessed).any (fun r => r.mlaSection.isUnsupported) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, InText.renderClustersWithIndex, List.all_map]
    rw [List.all_eq_true]
    intro c _
    exact StyledText.normalize_isNormalized _

theorem planDocument_notes_empty (doc : MLADocument) :
    (planDocument doc).notes = [] := rfl

private theorem stripOfflineAccessed_mlaSection (r : MLARecord) :
    (stripOfflineAccessed r).mlaSection = r.mlaSection := by
  unfold stripOfflineAccessed
  cases hasOnlinePresence r <;> rfl

theorem planDocument_refused_verdict (doc : MLADocument) (r : MLARecord)
    (hMem : r ∈ doc.records) (hUnsup : r.mlaSection.isUnsupported = true) :
    (planDocument doc).verdict = .refused := by
  unfold planDocument Audit.computeVerdict
  have hAny : (doc.records.map stripOfflineAccessed).any (fun x => x.mlaSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨stripOfflineAccessed r, List.mem_map_of_mem hMem,
      by rw [stripOfflineAccessed_mlaSection]; exact hUnsup⟩
  simp [hAny]

theorem planDocument_refused_empty (doc : MLADocument) (r : MLARecord)
    (hMem : r ∈ doc.records) (hUnsup : r.mlaSection.isUnsupported = true) :
    (planDocument doc).renderedClusters = [] ∧ (planDocument doc).bibliography = [] := by
  unfold planDocument
  have hAny : (doc.records.map stripOfflineAccessed).any (fun x => x.mlaSection.isUnsupported) = true := by
    rw [List.any_eq_true]
    exact ⟨stripOfflineAccessed r, List.mem_map_of_mem hMem,
      by rw [stripOfflineAccessed_mlaSection]; exact hUnsup⟩
  simp [hAny]

theorem explicitlyUnsupported_excluded (r : MLARecord)
    (h : r.mlaSection.isUnsupported = true) :
    includeInWorksCited r = false := by
  simp [includeInWorksCited, isExcludedFromWorksCited, h]

theorem inTextOnly_excluded (r : MLARecord) (h : r.inTextOnly = true) :
    includeInWorksCited r = false := by
  simp [includeInWorksCited, isExcludedFromWorksCited, h]

theorem secondaryOnly_excluded (r : MLARecord) (h : r.secondaryOnly = true) :
    includeInWorksCited r = false := by
  simp [includeInWorksCited, isExcludedFromWorksCited, h]

theorem explicitlyUnsupported_emits_diagnostic (r : MLARecord)
    (h : r.mlaSection.isUnsupported = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

private theorem mem_threeEmDashFlagsAux_fst (prev : Option Ch05_Authors.MLAAuthorGroupKey)
    (rs : List MLARecord) (p : MLARecord × Bool) (h : p ∈ threeEmDashFlagsAux prev rs) :
    p.1 ∈ rs := by
  induction rs generalizing prev with
  | nil => simp [threeEmDashFlagsAux] at h
  | cons r rest ih =>
    unfold threeEmDashFlagsAux at h
    cases hKey : Ch05_Authors.effectiveAuthorKey r with
    | none =>
      rw [hKey] at h
      rcases List.mem_cons.mp h with rfl | hT
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem r (ih none hT)
    | some k =>
      rw [hKey] at h
      rcases List.mem_cons.mp h with rfl | hT
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem r (ih (some k) hT)

theorem renderBibliography_only_included (rs : List MLARecord)
    (e : RenderedEntry) (he : e ∈ renderBibliography rs) :
    ∃ r ∈ rs, r.id = e.recordId ∧ includeInWorksCited r = true := by
  unfold renderBibliography applyThreeEmDashFlags sortRecords at he
  rw [List.mem_map] at he
  rcases he with ⟨p, hpMem, hpEq⟩
  have hrMem : p.1 ∈
      (mergeSort mlaCompareKeyed
        ((rs.filter includeInWorksCited).map fun r => (makeMLASortKey r, r))).map Prod.snd :=
    mem_threeEmDashFlagsAux_fst none _ p hpMem
  rw [List.mem_map] at hrMem
  rcases hrMem with ⟨q, hqMem, hqSnd⟩
  rw [mem_mergeSort, List.mem_map] at hqMem
  rcases hqMem with ⟨r, hrFilt, rfl⟩
  rw [List.mem_filter] at hrFilt
  exact ⟨r, hrFilt.1, by simpa [← hqSnd] using congrArg RenderedEntry.recordId hpEq, hrFilt.2⟩

def allNamedMLASections : List MLASection :=
  [.ch05_2_template, .ch05_100_book, .ch05_100_chapter,
   .ch05_100_journal, .ch05_100_magazine, .ch05_100_newspaper,
   .ch05_100_webpage, .ch05_100_film_tv, .ch05_100_audio_video,
   .ch05_100_social, .ch05_100_thesis, .ch05_100_gov_legal,
   .ch05_100_interview_comm, .mla_ai]

theorem all_named_sections_supported :
    allNamedMLASections.length = 14 ∧
    allNamedMLASections.all (fun s => !s.isUnsupported) = true := ⟨rfl, rfl⟩

theorem isUnsupported_iff_explicitlyUnsupported (s : MLASection) :
    s.isUnsupported = true ↔ ∃ sid, s = .explicitlyUnsupported sid := by
  cases s <;> simp [MLASection.isUnsupported]

end CampCite.MLA9.Proofs
