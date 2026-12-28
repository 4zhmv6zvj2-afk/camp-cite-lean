import CampCite.CTR13.Disambiguate
import CampCite.CTR13.InText
import CampCite.CTR13.Bibliography

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13

/-- Excluded records (`inTextOnly` or `explicitlyUnsupported`) never receive a bibliography year-letter suffix. -/
theorem assignYearSuffix_excluded_none (records : List CTRRecord) (clusters : List CitationCluster)
    (r : CTRRecord) (hExcl : includeInBibliography r = false) :
    assignYearSuffix records clusters r = none := by
  simp [assignYearSuffix, hExcl]

/-- Singleton collision groups never receive a year-letter suffix. -/
theorem assignYearSuffix_singleton_none (records : List CTRRecord) (clusters : List CitationCluster)
    (r : CTRRecord)
    (hSingle : (matchingGroup records clusters (collisionKey records r)).length <= 1) :
    assignYearSuffix records clusters r = none := by
  unfold assignYearSuffix
  by_cases hInc : includeInBibliography r = true
  . simp [hInc, hSingle]
  . have hFalse : includeInBibliography r = false := Bool.eq_false_iff.mpr hInc
    simp [hFalse]

private def suffixCharIdx (c : Char) : Nat :=
  match c with
  | 'a' => 0 | 'b' => 1 | 'c' => 2 | 'd' => 3 | 'e' => 4 | 'f' => 5
  | 'g' => 6 | 'h' => 7 | 'i' => 8 | 'j' => 9 | 'k' => 10 | 'l' => 11
  | 'm' => 12 | 'n' => 13 | 'o' => 14 | 'p' => 15 | 'q' => 16 | 'r' => 17
  | 's' => 18 | 't' => 19 | 'u' => 20 | 'v' => 21 | 'w' => 22 | 'x' => 23
  | 'y' => 24 | 'z' => 25 | _ => 26

private theorem suffixCharIdx_suffixChar (k : Nat) (hk : k < 26) :
    suffixCharIdx (suffixChar k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
  | k' + 26 => omega

theorem suffixChar_injective (i j : Nat) (hi : i < 26) (hj : j < 26)
    (hEq : suffixChar i = suffixChar j) : i = j := by
  have h1 := suffixCharIdx_suffixChar i hi
  have h2 := suffixCharIdx_suffixChar j hj
  rw [hEq] at h1
  exact h1.symm.trans h2

theorem indexOfRecordId_neq_of_ne_id (id1 id2 : RecordId) (rs : List CTRRecord)
    (hNe : id1 ≠ id2) (i j : Nat)
    (h1 : indexOfRecordId id1 rs = some i) (h2 : indexOfRecordId id2 rs = some j) :
    i ≠ j := by
  induction rs generalizing i j with
  | nil => simp [indexOfRecordId] at h1
  | cons r rest ih =>
    unfold indexOfRecordId at h1 h2
    by_cases he1 : (r.id == id1) = true
    . have hEq1 : r.id = id1 := beq_iff_eq.mp he1
      have he2 : (r.id == id2) = false := by
        rw [hEq1]
        exact beq_false_of_ne hNe
      simp only [he1, ↓reduceIte, Option.some.injEq] at h1
      simp only [he2, Bool.false_eq_true, ↓reduceIte] at h2
      cases hRest : indexOfRecordId id2 rest with
      | none => simp [hRest] at h2
      | some j' =>
        simp only [hRest, Option.map_some, Option.some.injEq] at h2
        omega
    . have he1f : (r.id == id1) = false := Bool.eq_false_iff.mpr he1
      simp only [he1f, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases he2 : (r.id == id2) = true
      . simp only [he2, ↓reduceIte, Option.some.injEq] at h2
        cases hRest : indexOfRecordId id1 rest with
        | none => simp [hRest] at h1
        | some i' =>
          simp only [hRest, Option.map_some, Option.some.injEq] at h1
          omega
      . have he2f : (r.id == id2) = false := Bool.eq_false_iff.mpr he2
        simp only [he2f, Bool.false_eq_true, ↓reduceIte] at h2
        cases hR1 : indexOfRecordId id1 rest with
        | none => simp [hR1] at h1
        | some i' =>
          cases hR2 : indexOfRecordId id2 rest with
          | none => simp [hR2] at h2
          | some j' =>
            simp only [hR1, Option.map_some, Option.some.injEq] at h1
            simp only [hR2, Option.map_some, Option.some.injEq] at h2
            have hNe' := ih i' j' hR1 hR2
            omega

/-- Distinct records in the same multi-item collision group (<= 26 items) receive unique suffixes. -/
theorem assignYearSuffix_unique_in_group (records : List CTRRecord) (clusters : List CitationCluster)
    (r1 r2 : CTRRecord)
    (hSameKey : collisionKey records r1 = collisionKey records r2)
    (hNeId : r1.id ≠ r2.id)
    (hInc1 : includeInBibliography r1 = true)
    (hInc2 : includeInBibliography r2 = true)
    (hMulti : (matchingGroup records clusters (collisionKey records r1)).length > 1)
    (hSmall : (matchingGroup records clusters (collisionKey records r1)).length <= 26)
    (i1 i2 : Nat)
    (hIdx1 : indexOfRecordId r1.id (matchingGroup records clusters (collisionKey records r1)) = some i1)
    (hIdx2 : indexOfRecordId r2.id (matchingGroup records clusters (collisionKey records r1)) = some i2)
    (hi1 : i1 < 26) (hi2 : i2 < 26) :
    assignYearSuffix records clusters r1 ≠ assignYearSuffix records clusters r2 := by
  have _ := hSmall
  unfold assignYearSuffix
  rw [← hSameKey]
  simp only [hInc1, hInc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIdx1, hIdx2]
  have hGt : ¬((matchingGroup records clusters (collisionKey records r1)).length ≤ 1) := by omega
  simp only [hGt, ↓reduceIte]
  intro hEq
  simp only [suffixChar?, hi1, hi2, ↓reduceIte] at hEq
  have hCharEq : suffixChar i1 = suffixChar i2 := Option.some.inj hEq
  have hIdxEq := suffixChar_injective i1 i2 hi1 hi2 hCharEq
  exact indexOfRecordId_neq_of_ne_id r1.id r2.id _ hNeId i1 i2 hIdx1 hIdx2 hIdxEq

/-- CTR 13th E.same_year_same_author: a work cited earlier in text strictly precedes a later-cited work. -/
theorem cmpFirstCited_earlier_lt (clusters : List CitationCluster) (r1 r2 : CTRRecord)
    (i1 i2 : Nat)
    (h1 : firstCitedIndex clusters r1.id = some i1)
    (h2 : firstCitedIndex clusters r2.id = some i2)
    (hLt : i1 < i2) :
    cmpFirstCited clusters r1 r2 = .lt := by
  simp [cmpFirstCited, h1, h2, cmpNat, hLt, Core.lexOrd]

/-- Cited works strictly precede uncited works when assigning `a`, `b`, ... suffixes. -/
theorem cmpFirstCited_cited_before_uncited (clusters : List CitationCluster) (r1 r2 : CTRRecord)
    (i1 : Nat)
    (h1 : firstCitedIndex clusters r1.id = some i1)
    (h2 : firstCitedIndex clusters r2.id = none) :
    cmpFirstCited clusters r1 r2 = .lt := by
  simp [cmpFirstCited, h1, h2]

/-- Bibliography and in-text lookups use the exact same `assignYearSuffix` function. -/
theorem suffixForRecordId_matches_assignYearSuffix (records : List CTRRecord)
    (clusters : List CitationCluster)
    (rid : RecordId) (r : CTRRecord) (hFound : lookupRecord? records rid = some r) :
    suffixForRecordId records clusters rid = assignYearSuffix records clusters r := by
  simp [suffixForRecordId, hFound]

/-- Different lead-author initials with the same surname and year trigger initial disambiguation. -/
theorem distinct_initials_trigger_needsLeadInitial (records : List CTRRecord)
    (r1 r2 : CTRRecord) (p1 p2 : Person)
    (hMem2 : r2 ∈ records) (hInc2 : includeInBibliography r2 = true)
    (hLead1 : leadPerson? r1 = some p1) (hLead2 : leadPerson? r2 = some p2)
    (hSameSur : foldSortChars p2.surname.chars = foldSortChars p1.surname.chars)
    (hSameDate : r2.date.collisionKey = r1.date.collisionKey)
    (hDiffInit : foldSortChars p2.initials.chars ≠ foldSortChars p1.initials.chars) :
    needsLeadInitial records r1 = true := by
  unfold needsLeadInitial
  rw [hLead1]
  rw [List.any_eq_true]
  refine ⟨r2, hMem2, ?_⟩
  have hNotUnsup : (!r2.ctrSection.isUnsupported) = true := by
    simp only [includeInBibliography, Bool.and_eq_true] at hInc2
    exact hInc2.2
  simp only [hNotUnsup, hLead2, hSameSur, hSameDate, beq_self_eq_true, Bool.true_and]
  exact bne_iff_ne.mpr hDiffInit

end CampCite.CTR13.Proofs
