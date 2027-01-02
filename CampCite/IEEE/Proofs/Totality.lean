import CampCite.IEEE.Plan

namespace CampCite.IEEE.Proofs

open CampCite.Core
open CampCite.IEEE
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatCommon
open CampCite.IEEE.FormatDates
open CampCite.IEEE.SecIII_Online

private theorem listHasPrefix_append_self (xs ys : List Char) :
    listHasPrefix (xs ++ ys) xs = true := by
  induction xs with
  | nil => cases ys <;> rfl
  | cons c rest ih =>
    simp only [List.cons_append, listHasPrefix, beq_self_eq_true, Bool.true_and]
    exact ih

private theorem prefixNumText_nonempty (num : Nat) :
    (prefixNumText num).isEmpty = false := by
  simp [prefixNumText, concatCleanLinear, CleanText.isEmpty, ct, CleanText.mkClean]

private theorem append_nonempty_of_left (a b : CleanText) (ha : a.isEmpty = false) :
    (CleanText.append a b).isEmpty = false := by
  simp only [CleanText.isEmpty, CleanText.append] at *
  cases h : a.chars with
  | nil => simp [h] at ha
  | cons _ _ => rfl

theorem renderNumberedReference_isNormalized (num : Nat) (r : IEEERecord) :
    StyledText.isNormalized (renderNumberedReference num r) = true := by
  unfold renderNumberedReference
  by_cases hEmp : (formatReferenceSegments r).isEmpty = true
  . simp [hEmp, StyledText.isNormalized]
  . simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
    have hNorm : StyledText.isNormalized (renderSegments (formatReferenceSegments r)) = true :=
      StyledText.normalize_isNormalized _
    have hPref := prefixNumText_nonempty num
    cases hBody : renderSegments (formatReferenceSegments r) with
    | nil =>
      simp [StyledText.isNormalized, StyledText.plainRun, hPref]
    | cons first rest =>
      rw [hBody] at hNorm
      rcases first with ⟨st, txt⟩
      cases st with
      | plain =>
        have hApp := append_nonempty_of_left (prefixNumText num) txt hPref
        cases rest with
        | nil => simp [StyledText.isNormalized, StyledText.plainRun, hApp]
        | cons r2 rs =>
          simp only [StyledText.isNormalized, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hNorm ⊢
          exact ⟨⟨hApp, hNorm.1.2⟩, hNorm.2⟩
      | italic | bold | superscript | smallCaps =>
        simp [StyledText.isNormalized, StyledText.plainRun, hPref, hNorm]

theorem renderNumberedReference_starts_with_bracket_plain (num : Nat) (r : IEEERecord)
    (hNonEmpty : (formatReferenceSegments r).isEmpty = false) :
    ∃ first rest,
      renderNumberedReference num r = first :: rest ∧
      first.style = .plain ∧
      first.text.isEmpty = false ∧
      listHasPrefix first.text.chars (prefixNumText num).chars = true := by
  unfold renderNumberedReference
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte]
  have hPref := prefixNumText_nonempty num
  cases hBody : renderSegments (formatReferenceSegments r) with
  | nil =>
    refine ⟨StyledText.plainRun (prefixNumText num), [], rfl, rfl, hPref, ?_⟩
    simpa [StyledText.plainRun] using listHasPrefix_append_self (prefixNumText num).chars []
  | cons first rest =>
    rcases first with ⟨st, txt⟩
    cases st with
    | plain =>
      refine ⟨StyledText.plainRun (CleanText.append (prefixNumText num) txt), rest, rfl, rfl,
        append_nonempty_of_left (prefixNumText num) txt hPref, ?_⟩
      exact listHasPrefix_append_self (prefixNumText num).chars txt.chars
    | italic | bold | superscript | smallCaps =>
      refine ⟨StyledText.plainRun (prefixNumText num), { style := _, text := txt } :: rest,
        rfl, rfl, hPref, ?_⟩
      simpa [StyledText.plainRun] using listHasPrefix_append_self (prefixNumText num).chars []

theorem planDocument_clusters_allClean (doc : IEEEDocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true := by
  rw [List.all_eq_true]
  intro c _
  exact StyledText.allClean_of_runs c.content

theorem planDocument_bib_allClean (doc : IEEEDocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  rw [List.all_eq_true]
  intro e _
  exact StyledText.allClean_of_runs e.content

private theorem renderClusterWithIndex_isNormalized (idx : IEEEDocIndex) (c : CitationCluster) :
    StyledText.isNormalized (InText.renderClusterWithIndex idx c).content = true := by
  unfold InText.renderClusterWithIndex
  cases c.mode with
  | narrative => exact StyledText.normalize_isNormalized _
  | parenthetical | quote =>
    dsimp only
    by_cases hEmp : ((InText.prepareClusterItems idx c.items).map InText.formatBracketText).isEmpty = true
    . simp [hEmp, StyledText.isNormalized]
    . simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
      by_cases hJ : (intercalateCleanLinear (ct ", ")
          ((InText.prepareClusterItems idx c.items).map InText.formatBracketText)).isEmpty = true
      . simp [hJ, StyledText.isNormalized]
      . simp [hJ, StyledText.isNormalized, StyledText.plainRun]

theorem planDocument_clusters_normalized (doc : IEEEDocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.isNormalized c.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.ieeeSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, InText.renderClustersWithIndex, List.all_map]
    rw [List.all_eq_true]
    intro c _
    exact renderClusterWithIndex_isNormalized _ c

theorem planDocument_bib_normalized (doc : IEEEDocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.ieeeSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, renderBibliographyWithIndex, List.all_map]
    rw [List.all_eq_true]
    intro p _
    exact renderNumberedReference_isNormalized p.1 p.2

theorem refused_format_empty (r : IEEERecord) (h : r.ieeeSection.isRefused = true) :
    formatReferenceSegments r = [] := by
  simp [formatReferenceSegments, h]

theorem refused_yields_refused (doc : IEEEDocument) (r : IEEERecord)
    (hMem : r ∈ doc.records) (hRef : r.ieeeSection.isRefused = true) :
    (planDocument doc).verdict = .refused := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.ieeeSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_clusters_empty (doc : IEEEDocument) (r : IEEERecord)
    (hMem : r ∈ doc.records) (hRef : r.ieeeSection.isRefused = true) :
    (planDocument doc).renderedClusters = [] := by
  unfold planDocument
  have hAny : doc.records.any (fun x => x.ieeeSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_bib_empty (doc : IEEEDocument) (r : IEEERecord)
    (hMem : r ∈ doc.records) (hRef : r.ieeeSection.isRefused = true) :
    (planDocument doc).bibliography = [] := by
  unfold planDocument
  have hAny : doc.records.any (fun x => x.ieeeSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_emits_diagnostic (r : IEEERecord) (h : r.ieeeSection.isRefused = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

theorem basis_eq_unsupported_iff_isUnsupported (s : IEEESection) :
    s.basis = .unsupported ↔ s.isUnsupported = true := by
  cases s <;> simp [IEEESection.basis, IEEESection.isUnsupported]

theorem isImplemented_iff_not_isUnsupported (s : IEEESection) :
    s.isImplemented = !s.isUnsupported := by
  cases s <;> rfl

theorem isRefused_eq_isUnsupported (s : IEEESection) :
    s.isRefused = s.isUnsupported := by
  cases s <;> rfl

theorem implemented_has_ieeeOfficial_basis (s : IEEESection)
    (h : s.isImplemented = true) : s.basis = .ieeeOfficial := by
  cases s <;> simp_all [IEEESection.isImplemented, IEEESection.basis]

theorem basis_code_nonempty (b : IEEEBasis) : b.code.isEmpty = false := by
  cases b <;> rfl

theorem section_parse_code_named (s : IEEESection)
    (h : s.isUnsupported = false) : IEEESection.parse s.code = some s := by
  cases s <;> simp_all [IEEESection.isUnsupported, IEEESection.code, IEEESection.parse]

theorem formatDateInParensIEEE_no_double_parens :
    formatDateInParensIEEE .noDate none = ct "(n.d.)" := rfl

theorem monthAbbrevIEEE_may_no_period :
    monthAbbrevIEEE 5 = ct "May" := rfl

theorem monthAbbrevIEEE_other_months_dotted (m : Nat)
    (hLo : 1 ≤ m) (hHi : m ≤ 12) (hNotMay : m ≠ 5) :
    (monthAbbrevIEEE m).chars.getLast? = some '.' := by
  match m with
  | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | 5 => exact False.elim (hNotMay rfl)
  | 0 => omega
  | n + 13 => omega

theorem displayDoiIEEE_useDoiUrl_true (u : NormalizedUrl) :
    displayDoiIEEE true u = u.raw := rfl

theorem appendOnlineTail_print_ensures_period (segs : List IEEESegment) (r : IEEERecord)
    (hAcc : r.accessedDate = none) (hDoi : r.doi = none) (hUrl : r.url = none) :
    appendOnlineTail segs r = ensureTerminalPeriod segs := by
  simp [appendOnlineTail, appendOnlineTailWithMedium, appendAvailabilityTail, hAcc, hDoi, hUrl]

end CampCite.IEEE.Proofs
