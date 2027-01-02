import CampCite.Vancouver.Plan

namespace CampCite.Vancouver.Proofs

open CampCite.Core
open CampCite.Vancouver
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def allPlain (st : StyledText) : Bool :=
  st.all (fun r => r.style == .plain)

theorem renderPlainText_allPlain (t : CleanText) :
    allPlain (renderPlainText t) = true := by
  unfold renderPlainText
  by_cases h : t.isEmpty = true
  . simp [h, allPlain]
  . simp [h, allPlain, StyledText.plainRun]

theorem renderPlainText_isNormalized (t : CleanText) :
    StyledText.isNormalized (renderPlainText t) = true := by
  unfold renderPlainText
  by_cases h : t.isEmpty = true
  . simp [h, StyledText.isNormalized]
  . simp [h, StyledText.isNormalized, StyledText.plainRun]

/-- Universal zero-italics invariant: every run in clusters and bibliography is strictly `.plain`. -/
theorem planDocument_zeroItalics (doc : VancouverDocument) :
    (planDocument doc).renderedClusters.all (fun c => allPlain c.content) = true ∧
    (planDocument doc).bibliography.all (fun e => allPlain e.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.vancouverSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte,
      InText.renderClustersWithIndex,
      renderBibliographyWithIndex, renderNumberedReference, List.all_map]
    constructor
    . rw [List.all_eq_true]; intro c _; exact renderPlainText_allPlain _
    . rw [List.all_eq_true]; intro p _
      simp only [Function.comp_apply]
      by_cases hEmp : (formatReferenceText p.2).isEmpty = true
      . simp [hEmp, allPlain]
      . simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
        exact renderPlainText_allPlain _

theorem planDocument_allClean (doc : VancouverDocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true ∧
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  constructor
  . rw [List.all_eq_true]; intro c _; exact StyledText.allClean_of_runs c.content
  . rw [List.all_eq_true]; intro e _; exact StyledText.allClean_of_runs e.content

theorem planDocument_clusters_normalized (doc : VancouverDocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.isNormalized c.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.vancouverSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte,
      InText.renderClustersWithIndex, List.all_map]
    rw [List.all_eq_true]; intro c _; exact renderPlainText_isNormalized _

theorem planDocument_bib_normalized (doc : VancouverDocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.vancouverSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte,
      renderBibliographyWithIndex, List.all_map]
    rw [List.all_eq_true]; intro p _
    simp only [Function.comp_apply, renderNumberedReference]
    by_cases hEmp : (formatReferenceText p.2).isEmpty = true
    . simp [hEmp, StyledText.isNormalized]
    . simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
      exact renderPlainText_isNormalized _

theorem planDocument_refused_empty (doc : VancouverDocument) (r : VancouverRecord)
    (hMem : r ∈ doc.records) (hRef : r.vancouverSection.isRefused = true) :
    (planDocument doc).verdict = .refused ∧
    (planDocument doc).renderedClusters = [] ∧
    (planDocument doc).bibliography = [] := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.vancouverSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem planDocument_notes_empty (doc : VancouverDocument) :
    (planDocument doc).notes = [] := rfl

theorem refused_format_empty (r : VancouverRecord) (h : r.vancouverSection.isRefused = true) :
    formatReferenceText r = CleanText.empty := by
  simp [formatReferenceText, h]

theorem personalComm_format_empty (r : VancouverRecord)
    (h : r.vancouverSection = .ch13_personal_comm) :
    formatReferenceText r = CleanText.empty := by
  cases r; simp only at h; subst h
  simp [formatReferenceText, VancouverSection.isRefused, VancouverSection.isUnsupported,
    VancouverSection.isImplemented, FormatNormalize.normalizeRecord,
    FormatNormalize.normalizeOptionalFields, Sections.Ch13_PersonalComm.formatPersonalComm]

theorem refused_emits_diagnostic (r : VancouverRecord) (h : r.vancouverSection.isRefused = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

theorem basis_eq_unsupported_iff_isUnsupported (s : VancouverSection) :
    s.basis = .unsupported ↔ s.isUnsupported = true := by
  cases s <;> simp [VancouverSection.basis, VancouverSection.isUnsupported]

theorem isImplemented_iff_not_isUnsupported (s : VancouverSection) :
    s.isImplemented = !s.isUnsupported := by
  cases s <;> rfl

theorem isRefused_eq_isUnsupported (s : VancouverSection) :
    s.isRefused = s.isUnsupported := by
  cases s <;> rfl

theorem implemented_has_citingMedicine_basis (s : VancouverSection)
    (h : s.isImplemented = true) : s.basis = .citingMedicine := by
  cases s <;> simp_all [VancouverSection.isImplemented, VancouverSection.basis]

theorem basis_code_nonempty (b : VancouverBasis) : b.code.isEmpty = false := by
  cases b <;> rfl

theorem monthAbbrevVancouver_three_chars_no_dot (m : Nat) (hLo : 1 ≤ m) (hHi : m ≤ 12) :
    (monthAbbrevVancouver m).chars.length = 3 ∧
    (monthAbbrevVancouver m).chars.contains '.' = false := by
  match m with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl⟩
  | 0 => omega
  | n + 13 => omega

theorem formatDateStatusVancouver_noDate :
    formatDateStatusVancouver .noDate = ct "[date unknown]" := rfl

theorem elidePageRange_same_eq_single (n : Nat) :
    elidePageRange n n = CleanText.ofNat n := by
  simp [elidePageRange]

theorem elidePageRange_mismatched_digits_unelided (s f : Nat)
    (hNe : s ≠ f) (hLen : (CleanText.ofNat s).chars.length ≠ (CleanText.ofNat f).chars.length) :
    elidePageRange s f = concatCleanLinear [CleanText.ofNat s, ct "-", CleanText.ofNat f] := by
  unfold elidePageRange
  have hBeq : (s == f) = false := beq_false_of_ne hNe
  have hLenBne : ((CleanText.ofNat s).chars.length != (CleanText.ofNat f).chars.length) = true :=
    bne_iff_ne.mpr hLen
  simp [hBeq, hLenBne]

theorem joinNamesVancouver_seven_plus_et_al (hasEtAl : Bool) (names : List CleanText)
    (hLen : (names.filter (fun n => !n.isEmpty)).length > 6) :
    joinNamesVancouver hasEtAl names =
      CleanText.append
        (intercalateCleanLinear (ct ", ") ((names.filter (fun n => !n.isEmpty)).take 6))
        (ct ", et al.") := by
  unfold joinNamesVancouver
  have hNonEmp : (names.filter (fun n => !n.isEmpty)).isEmpty = false := by
    cases h : names.filter (fun n => !n.isEmpty) with
    | nil => simp [h] at hLen
    | cons _ _ => rfl
  simp [hNonEmp, hLen]

theorem joinNamesVancouver_six_no_et_al (a b c d e f : CleanText)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false) (hc : c.isEmpty = false)
    (hd : d.isEmpty = false) (he : e.isEmpty = false) (hf : f.isEmpty = false) :
    joinNamesVancouver false [a, b, c, d, e, f] =
      intercalateCleanLinear (ct ", ") [a, b, c, d, e, f] := by
  unfold joinNamesVancouver
  simp [ha, hb, hc, hd, he, hf]

private theorem append_endsWithDot_of_nonempty_right (a b : CleanText)
    (hb : b.isEmpty = false) :
    endsWithDotChars (CleanText.append a b).chars = endsWithDotChars b.chars := by
  simp only [endsWithDotChars, CleanText.append, CleanText.isEmpty] at *
  cases h : b.chars with
  | nil => simp [h] at hb
  | cons c cs =>
    rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)]
    rfl

private theorem availableFrom_no_trailing_dot (u : NormalizedUrl) :
    endsWithDotChars (CleanText.append (ct "Available from: ") u.raw).chars = false := by
  have huNonEmp : u.raw.isEmpty = false := by
    have hSch := u.validScheme
    cases h : u.raw.chars with
    | nil => simp [hasHttpSchemeChars, stripHttpSchemeChars, h] at hSch
    | cons _ _ => simp [CleanText.isEmpty, h]
  rw [append_endsWithDot_of_nonempty_right _ _ huNonEmp]
  exact u.noTrailingDot

private theorem appendSpace_no_trailing_dot (a b : CleanText)
    (hbNonEmp : b.isEmpty = false) (hbNoDot : endsWithDotChars b.chars = false) :
    endsWithDotChars (appendSpace a b).chars = false := by
  unfold appendSpace
  simp only [hbNonEmp, Bool.false_eq_true, ↓reduceIte]
  by_cases ha : a.isEmpty = true
  . simp [ha, hbNoDot]
  . simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases a.chars.getLast? with
    | none => exact hbNoDot
    | some c =>
      by_cases hw : isUnicodeWhitespace c = true
      . simp only [hw, ↓reduceIte]
        rw [append_endsWithDot_of_nonempty_right a b hbNonEmp]; exact hbNoDot
      . simp only [hw, Bool.false_eq_true, ↓reduceIte]
        have hEq : (concatCleanLinear [a, ct " ", b]).chars =
            (CleanText.append (CleanText.append a (ct " ")) b).chars := by
          simp [concatCleanLinear, CleanText.append, List.append_assoc]
        rw [hEq, append_endsWithDot_of_nonempty_right _ b hbNonEmp]; exact hbNoDot

private theorem appendPeriod_no_trailing_dot (a b : CleanText)
    (hbNonEmp : b.isEmpty = false) (hbNoDot : endsWithDotChars b.chars = false) :
    endsWithDotChars (appendPeriod a b).chars = false := by
  unfold appendPeriod
  simp only [hbNonEmp, Bool.false_eq_true, ↓reduceIte]
  by_cases ha : a.isEmpty = true
  . simp [ha, hbNoDot]
  . simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact appendSpace_no_trailing_dot _ _ hbNonEmp hbNoDot

theorem appendIdentifiersTail_url_only_no_trailing_dot (body : CleanText) (r : VancouverRecord)
    (u : NormalizedUrl) (hUrl : r.url = some u) (hDoi : r.doi = none)
    (hPmid : r.pmid = none) (hPmcid : r.pmcid = none) :
    endsWithDotChars (appendIdentifiersTail body r).chars = false := by
  unfold appendIdentifiersTail
  have hNoIds : formatPmidPmcid? none none = none := rfl
  simp only [hUrl, hDoi, hPmid, hPmcid, hNoIds]
  have hAvailNonEmp : (CleanText.append (ct "Available from: ") u.raw).isEmpty = false := by
    simp [CleanText.isEmpty, CleanText.append, ct, CleanText.mkClean]
  exact appendPeriod_no_trailing_dot _ _ hAvailNonEmp (availableFrom_no_trailing_dot u)

end CampCite.Vancouver.Proofs
