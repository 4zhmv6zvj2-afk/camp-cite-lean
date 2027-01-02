import CampCite.MLA9.Plan

namespace CampCite.MLA9.Proofs

open CampCite.Core
open CampCite.MLA9

theorem refused_record_format_empty (r : MLARecord) (dash : Bool)
    (h : r.mlaSection.isUnsupported = true) :
    Ch05_Formats.formatReferenceSegments dash r = [] := by
  simp [Ch05_Formats.formatReferenceSegments, h]

private theorem hasOnlinePresence_normalizeOptionalFields (r : MLARecord) :
    hasOnlinePresence (FormatNormalize.normalizeOptionalFields r) = hasOnlinePresence r := by
  cases hSc : r.secondContainer with
  | none => simp [hasOnlinePresence, FormatNormalize.normalizeOptionalFields, hSc]
  | some c2 => simp [hasOnlinePresence, FormatNormalize.normalizeOptionalFields, FormatNormalize.normalizeContainer, hSc]

private theorem hasOnlinePresence_normalizeRecord (r : MLARecord) :
    hasOnlinePresence (FormatNormalize.normalizeRecord r) = hasOnlinePresence r := by
  unfold FormatNormalize.normalizeRecord
  simpa [hasOnlinePresence] using hasOnlinePresence_normalizeOptionalFields r

private theorem formatContainer_ignores_accessedDate (c : MLAContainer) (a1 a2 : Option PartialDate) :
    Ch05_Containers.formatContainer { c with accessedDate := a1 } =
    Ch05_Containers.formatContainer { c with accessedDate := a2 } := rfl

theorem offline_record_ignores_accessedDate (r : MLARecord) (dash : Bool)
    (hOff : hasOnlinePresence r = false) (a1 a2 : Option PartialDate) :
    Ch05_Formats.formatReferenceSegments dash { r with accessedDate := a1 } =
    Ch05_Formats.formatReferenceSegments dash { r with accessedDate := a2 } := by
  have hOn1 : hasOnlinePresence (FormatNormalize.normalizeRecord { r with accessedDate := a1 }) = false := by
    rw [hasOnlinePresence_normalizeRecord]; exact hOff
  have hOn2 : hasOnlinePresence (FormatNormalize.normalizeRecord { r with accessedDate := a2 }) = false := by
    rw [hasOnlinePresence_normalizeRecord]; exact hOff
  unfold Ch05_Formats.formatReferenceSegments Ch05_Elements.formatAccessedElement
    Ch05_Containers.formatContainers Ch05_Containers.recordContainers
    Ch05_Containers.buildContainer1
  dsimp only
  rw [hOn1, hOn2]
  cases hSc : r.secondContainer <;>
    simp only [FormatNormalize.normalizeRecord, FormatNormalize.normalizeOptionalFields,
      Option.map_none, Option.map_some, List.map_cons, List.map_nil,
      Bool.not_false, ↓reduceIte] <;>
    rfl

theorem offline_diagnose_ignores_accessedDate (r : MLARecord)
    (hOff : hasOnlinePresence r = false) (a1 a2 : Option PartialDate) :
    Audit.diagnoseRecord { r with accessedDate := a1 } =
    Audit.diagnoseRecord { r with accessedDate := a2 } := by
  have hOn1 : hasOnlinePresence (FormatNormalize.normalizeOptionalFields { r with accessedDate := a1 }) = false := by
    rw [hasOnlinePresence_normalizeOptionalFields]; exact hOff
  have hOn2 : hasOnlinePresence (FormatNormalize.normalizeOptionalFields { r with accessedDate := a2 }) = false := by
    rw [hasOnlinePresence_normalizeOptionalFields]; exact hOff
  unfold Audit.diagnoseRecord Audit.commonRecordDiags
  dsimp only
  rw [hOn1, hOn2]
  rfl

theorem periodical_ignores_publisher (r : MLARecord) (dash : Bool)
    (hPer : r.mlaSection.isPeriodical = true) (p1 p2 : Option CleanText) :
    Ch05_Formats.formatReferenceSegments dash { r with publisher := p1 } =
    Ch05_Formats.formatReferenceSegments dash { r with publisher := p2 } := by
  cases r with
  | mk id sec cr ed tr oc et tit tpc st itd isa ct cpc ver num vol iss pub pp dt od loc lctr doi url acc gen inst hdl sc ito so =>
    cases sec <;> simp [MLASection.isPeriodical] at hPer
    all_goals
      unfold Ch05_Formats.formatReferenceSegments Ch05_Containers.formatContainers
        Ch05_Containers.recordContainers Ch05_Containers.buildContainer1
        Ch05_Containers.shouldOmitPublisher Ch05_Elements.formatPublisher
        FormatNormalize.normalizeRecord FormatNormalize.normalizeOptionalFields
      rfl

theorem post1900_book_ignores_publisherPlace (r : MLARecord) (dash : Bool) (d : PartialDate)
    (hBook : r.mlaSection = .ch05_100_book) (hDate : r.date = .published d)
    (hYear : d.year ≥ 1900) (pp1 pp2 : Option CleanText) :
    Ch05_Formats.formatReferenceSegments dash { r with publisherPlace := pp1 } =
    Ch05_Formats.formatReferenceSegments dash { r with publisherPlace := pp2 } := by
  cases r with
  | mk id sec cr ed tr oc et tit tpc st itd isa ct cpc ver num vol iss pub pp dt od loc lctr doi url acc gen inst hdl sc ito so =>
    simp only at hBook hDate
    subst hBook
    subst hDate
    have hNotLt : ¬(d.year < 1900) := Nat.not_lt.mpr hYear
    unfold Ch05_Formats.formatReferenceSegments Ch05_Containers.formatContainers
      Ch05_Containers.recordContainers Ch05_Containers.buildContainer1
      Ch05_Containers.pre1900BookPlace? FormatDates.publicationYear?
      FormatNormalize.normalizeRecord FormatNormalize.normalizeOptionalFields
    simp only [hNotLt, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    rfl

theorem non_thesis_ignores_institution (r : MLARecord) (dash : Bool)
    (hNotThesis : r.mlaSection ≠ .ch05_100_thesis) (i1 i2 : Option CleanText) :
    Ch05_Formats.formatReferenceSegments dash { r with institution := i1 } =
    Ch05_Formats.formatReferenceSegments dash { r with institution := i2 } := by
  cases r with
  | mk id sec cr ed tr oc et tit tpc st itd isa ct cpc ver num vol iss pub pp dt od loc lctr doi url acc gen inst hdl sc ito so =>
    simp only at hNotThesis
    cases sec
    all_goals first
      | exact False.elim (hNotThesis rfl)
      | rfl

theorem non_social_ignores_handle (r : MLARecord) (dash : Bool)
    (hNotSocial : r.mlaSection ≠ .ch05_100_social) (h1 h2 : Option CleanText) :
    Ch05_Formats.formatReferenceSegments dash { r with handle := h1 } =
    Ch05_Formats.formatReferenceSegments dash { r with handle := h2 } := by
  cases r with
  | mk id sec cr ed tr oc et tit tpc st itd isa ct cpc ver num vol iss pub pp dt od loc lctr doi url acc gen inst hdl sc ito so =>
    simp only at hNotSocial
    cases sec
    all_goals first
      | exact False.elim (hNotSocial rfl)
      | rfl

theorem sortKey_ignores_non_collation_fields (r : MLARecord)
    (pp1 pp2 ver1 ver2 num1 num2 vol1 vol2 iss1 iss2 : Option CleanText)
    (acc1 acc2 : Option PartialDate) (loc1 loc2 : Option Locator) :
    makeMLASortKey
      { r with publisherPlace := pp1, version := ver1,
               number := num1, volume := vol1, issue := iss1,
               accessedDate := acc1, locator := loc1 } =
    makeMLASortKey
      { r with publisherPlace := pp2, version := ver2,
               number := num2, volume := vol2, issue := iss2,
               accessedDate := acc2, locator := loc2 } := rfl

end CampCite.MLA9.Proofs
