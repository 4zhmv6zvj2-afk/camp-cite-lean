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

private theorem listHasPrefix_len : ∀ {xs ys : List Char},
    listHasPrefix xs ys = true → ys.length ≤ xs.length
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => by simp [listHasPrefix] at h
  | x :: xs, y :: ys, h => by
    simp only [listHasPrefix, Bool.and_eq_true] at h
    exact Nat.succ_le_succ (listHasPrefix_len h.2)

private theorem prefixNumText_nonempty (num : Nat) :
    (prefixNumText num).isEmpty = false := by
  simp [prefixNumText, concatCleanLinear, CleanText.isEmpty, ct, CleanText.mkClean]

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
        have hApp : (CleanText.append (prefixNumText num) txt).isEmpty = false := by
          simp [prefixNumText, concatCleanLinear, CleanText.isEmpty, CleanText.append, ct, CleanText.mkClean]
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
      have hApp : (CleanText.append (prefixNumText num) txt).isEmpty = false := by
        simp [prefixNumText, concatCleanLinear, CleanText.isEmpty, CleanText.append, ct, CleanText.mkClean]
      refine ⟨StyledText.plainRun (CleanText.append (prefixNumText num) txt), rest, rfl, rfl, hApp, ?_⟩
      exact listHasPrefix_append_self (prefixNumText num).chars txt.chars
    | italic | bold | superscript | smallCaps =>
      refine ⟨StyledText.plainRun (prefixNumText num), { style := _, text := txt } :: rest,
        rfl, rfl, hPref, ?_⟩
      simpa [StyledText.plainRun] using listHasPrefix_append_self (prefixNumText num).chars []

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

theorem formatDateInParensIEEE_no_double_parens (pubStatus : Option IEEEPubStatus) :
    listHasPrefix (formatDateInParensIEEE .noDate pubStatus).chars ['(', '('] = false ∧
    (formatDateInParensIEEE .noDate pubStatus).chars.head? = some '(' := by
  cases pubStatus with
  | none => exact ⟨rfl, rfl⟩
  | some ps => cases ps <;> exact ⟨rfl, rfl⟩

theorem formatDateStatusIEEE_nodate_flag_iff (ds : DateStatus) (pubStatus : Option IEEEPubStatus) :
    (formatDateStatusIEEE ds pubStatus).2 = true ↔ (pubStatus = none ∧ ds = .noDate) := by
  cases pubStatus with
  | none => cases ds <;> simp [formatDateStatusIEEE]
  | some ps => cases ps <;> cases ds <;> simp [formatDateStatusIEEE]

theorem monthAbbrevIEEE_period_rule (m : Nat) (hLo : 1 ≤ m) (hHi : m ≤ 12) :
    (monthAbbrevIEEE m).isEmpty = false ∧
    ((monthAbbrevIEEE m).chars.getLast? = some '.' ↔ m ≠ 5) := by
  match m with
  | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    exact ⟨rfl, by simp [monthAbbrevIEEE, ct, CleanText.mkClean]⟩
  | 5 =>
    exact ⟨rfl, by simp [monthAbbrevIEEE, ct, CleanText.mkClean]⟩
  | 0 => omega
  | n + 13 => omega

theorem displayDoiIEEE_prefix_behavior (u : NormalizedUrl) :
    displayDoiIEEE true u = u.raw ∧
    (displayDoiIEEE false u).chars.length ≤ u.raw.chars.length ∧
    (listHasPrefix (u.raw.chars.map Title.asciiToLower) "https://doi.org/".toList = true →
      (displayDoiIEEE false u).chars = u.raw.chars.drop 16) := by
  refine ⟨rfl, ?_, ?_⟩
  . unfold displayDoiIEEE
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hLe : ∀ (n : Nat),
        (if (n == 0) = true then u.raw
         else ⟨u.raw.chars.drop n, isCleanChars_drop n u.raw.chars u.raw.clean⟩).chars.length ≤
          u.raw.chars.length := fun n => by
      by_cases h : (n == 0) = true
      . simp [h]
      . simp [h]
    exact hLe _
  . intro hPre
    have hLen : 16 ≤ u.raw.chars.length := by
      simpa using listHasPrefix_len hPre
    have hStep : ∀ (n : Nat), n = 16 →
        (if (n == 0) = true then u.raw
         else ⟨u.raw.chars.drop n, isCleanChars_drop n u.raw.chars u.raw.clean⟩).chars =
          u.raw.chars.drop 16 := by
      intro n hn; subst hn; rfl
    unfold displayDoiIEEE
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hStep
    simp only [stripDoiPrefixChars, hPre, ↓reduceIte, List.length_drop, List.length_map]
    exact Nat.sub_sub_self hLen

theorem appendOnlineTail_print_ensures_period (segs : List IEEESegment) (r : IEEERecord)
    (hAcc : r.accessedDate = none) (hDoi : r.doi = none) (hUrl : r.url = none) :
    appendOnlineTail segs r = ensureTerminalPeriod segs := by
  simp [appendOnlineTail, appendOnlineTailWithMedium, appendAvailabilityTail, hAcc, hDoi, hUrl]

end CampCite.IEEE.Proofs
