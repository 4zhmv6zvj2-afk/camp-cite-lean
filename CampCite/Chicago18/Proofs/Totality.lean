import CampCite.Chicago18.Plan

namespace CampCite.Chicago18.Proofs

open CampCite.Core
open CampCite.Chicago18
open CampCite.Chicago18.Sections.Ch14_Common

private theorem renderSuperscriptCluster_isNormalized (n : Nat) (c : CitationCluster) :
    StyledText.isNormalized (Notes.renderSuperscriptCluster n c).content = true :=
  StyledText.normalize_isNormalized _

private theorem renderSuperscriptClustersGo_normalized :
    ∀ (n : Nat) (cs : List CitationCluster),
      (Notes.renderSuperscriptClustersGo n cs).all (fun c => StyledText.isNormalized c.content) = true
  | _, [] => rfl
  | n, c :: cs => by
    simp [Notes.renderSuperscriptClustersGo, renderSuperscriptCluster_isNormalized n c,
      renderSuperscriptClustersGo_normalized (n + 1) cs]

private theorem renderNotesGo_normalized (idx : ChicagoDocIndex) (t : BST (RecordId × Nat)) :
    ∀ (noteNum pos : Nat) (cs : List CitationCluster),
      (Notes.renderNotesGo idx t noteNum pos cs).all (fun n => StyledText.isNormalized n.content) = true
  | _, _, [] => rfl
  | noteNum, pos, c :: cs => by
    simp [Notes.renderNotesGo, renderSegments, StyledText.normalize_isNormalized,
      renderNotesGo_normalized idx t (noteNum + 1) _ cs]

theorem planDocument_allClean (doc : Chicago18Document) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true ∧
    (planDocument doc).notes.all (fun n => StyledText.allClean n.content) = true ∧
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  refine ⟨?_, ?_, ?_⟩
  . rw [List.all_eq_true]; intro c _; exact StyledText.allClean_of_runs c.content
  . rw [List.all_eq_true]; intro n _; exact StyledText.allClean_of_runs n.content
  . rw [List.all_eq_true]; intro e _; exact StyledText.allClean_of_runs e.content

theorem planDocument_allNormalized (doc : Chicago18Document) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.isNormalized c.content) = true ∧
    (planDocument doc).notes.all (fun n => StyledText.isNormalized n.content) = true ∧
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.chicagoSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte]
    have hBib : ∀ (sys : ChicagoSystem),
        (renderBibliographyWithIndex (buildChicagoDocIndex sys doc.records) doc.records).all
          (fun e => StyledText.isNormalized e.content) = true := fun sys => by
      simp only [renderBibliographyWithIndex, List.all_map]
      rw [List.all_eq_true]
      intro r _
      exact StyledText.normalize_isNormalized _
    cases hSys : doc.system with
    | notesBib =>
      refine ⟨renderSuperscriptClustersGo_normalized 1 doc.clusters,
              renderNotesGo_normalized _ _ 1 0 doc.clusters, hBib .notesBib⟩
    | authorDate =>
      refine ⟨?_, rfl, hBib .authorDate⟩
      simp only [AuthorDate.renderClustersWithIndex, List.all_map]
      rw [List.all_eq_true]
      intro c _
      exact StyledText.normalize_isNormalized _

theorem planDocument_refused_clears_all (doc : Chicago18Document) (r : Chicago18Record)
    (hMem : r ∈ doc.records) (hRef : r.chicagoSection.isRefused = true) :
    (planDocument doc).verdict = .refused ∧
    (planDocument doc).renderedClusters = [] ∧
    (planDocument doc).notes = [] ∧
    (planDocument doc).bibliography = [] := by
  have hAny : doc.records.any (fun x => x.chicagoSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [planDocument, Audit.computeVerdict, hAny]

theorem refused_emits_diagnostic (r : Chicago18Record) (h : r.chicagoSection.isRefused = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

theorem personalComm_omitted_from_bibliography (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (hSec : r.chicagoSection = .ch14_personal_comm) :
    includeInBibliography r = false ∧ formatBibSegments sys suf r = [] := by
  have hNoteOnly : r.isNoteOrTextOnly = true := by
    simp [Chicago18Record.isNoteOrTextOnly, Chicago18Section.isNoteOrTextOnly, hSec]
  exact ⟨by simp [includeInBibliography, hNoteOnly], by simp [formatBibSegments, hNoteOnly]⟩

theorem unsharedGenAI_omitted_from_bibliography (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (hSec : r.chicagoSection = .ch14_generative_ai)
    (hUrl : r.url = none) (hDoi : r.doi = none) :
    includeInBibliography r = false ∧ formatBibSegments sys suf r = [] := by
  have hNoteOnly : r.isNoteOrTextOnly = true := by
    simp [Chicago18Record.isNoteOrTextOnly, Chicago18Record.hasShareableLink,
      Chicago18Section.isNoteOrTextOnly, hSec, hUrl, hDoi]
  exact ⟨by simp [includeInBibliography, hNoteOnly], by simp [formatBibSegments, hNoteOnly]⟩

theorem sharedGenAI_included_in_bibliography (r : Chicago18Record)
    (hSec : r.chicagoSection = .ch14_generative_ai)
    (hLink : r.url.isSome = true ∨ r.doi.isSome = true) :
    includeInBibliography r = true := by
  have hHas : r.hasShareableLink = true := by
    unfold Chicago18Record.hasShareableLink
    rcases hLink with h | h <;> simp [h]
  simp [includeInBibliography, Chicago18Section.isUnsupported,
    Chicago18Record.isNoteOrTextOnly, Chicago18Section.isNoteOrTextOnly, hSec, hHas]

theorem bibliographyRecords_excludes_noteOrTextOnly (idx : ChicagoDocIndex)
    (records : List Chicago18Record) (r : Chicago18Record)
    (hMem : r ∈ bibliographyRecords idx records) :
    r.isNoteOrTextOnly = false ∧ r.chicagoSection.isUnsupported = false := by
  unfold bibliographyRecords sortRecords at hMem
  obtain ⟨⟨_, r'⟩, hInSorted, rfl⟩ := List.mem_map.mp hMem
  have hInKeyed := (mem_mergeSort chicagoCompareKeyed _ _).mp hInSorted
  obtain ⟨r0, hInFilt, hPairEq⟩ := List.mem_map.mp hInKeyed
  injection hPairEq with _ hEqR
  subst hEqR
  have ⟨_, hPred⟩ := List.mem_filter.mp hInFilt
  simp only [includeInBibliography, Bool.and_eq_true, Bool.not_eq_true'] at hPred
  exact ⟨hPred.1.2, hPred.1.1⟩

end CampCite.Chicago18.Proofs
