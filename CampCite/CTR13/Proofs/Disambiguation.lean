import CampCite.CTR13.Disambiguate
import CampCite.CTR13.InText
import CampCite.CTR13.Bibliography
import CampCite.CTR13.Proofs.SortOrder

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
  simp only [suffixChar?, Core.suffixChar?, hi1, hi2, ↓reduceIte] at hEq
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

-- ---------------------------------------------------------------------------
-- Running-index (`DocIndex`) BST and suffix correctness proofs
-- ---------------------------------------------------------------------------

private theorem cmpSuffixWorkItem_asymm (a b : SuffixWorkItem) :
    cmpSuffixWorkItem a b = .lt ↔ cmpSuffixWorkItem b a = .gt := by
  simp only [cmpSuffixWorkItem, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpCharListPair_asymm a.collKey b.collKey, cmpCharListPair_eq_iff,
    cmpOptNat_asymm a.firstIdx b.firstIdx, cmpOptNat_eq_iff,
    ctrCompareKey_asymm a.sortKey b.sortKey, ctrCompareKey_eq_iff,
    cmpCharList_asymm a.recordId.chars b.recordId.chars]
  constructor
  . rintro (h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨h1.symm, Or.inl h⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inl h⟩⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm, h⟩⟩⟩
  . rintro (h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨h1.symm, Or.inl h⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inl h⟩⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm, h⟩⟩⟩

private theorem buildSuffixWorkItems_nodup (leadTree : BST (List Char × List Char))
    (citedTree : BST (RecordId × Nat)) (records : List CTRRecord)
    (hNd : (records.map CTRRecord.id).Nodup) :
    ((buildSuffixWorkItems leadTree citedTree records).map SuffixWorkItem.recordId).Nodup := by
  unfold buildSuffixWorkItems
  simp only [List.map_map, Function.comp_def]
  exact ((List.filter_sublist (l := records)).map CTRRecord.id).nodup hNd

theorem docIndex_lookupRecord_sound (records : List CTRRecord) (clusters : List CitationCluster)
    (rid : RecordId) (r : CTRRecord)
    (hFound : (buildDocIndex records clusters).lookupRecord rid = some r) :
    r ∈ records ∧ r.id = rid := by
  unfold DocIndex.lookupRecord buildDocIndex buildRecordMap at hFound
  dsimp only at hFound
  let pairs := records.map fun r => (r.id, r)
  cases hBst : bstFind (fun k (e : RecordId × CTRRecord) => cmpCharList k e.1.chars) rid.chars
      (bstOfSorted (dedupFirstByKey (fun p => p.1.chars)
        (mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs))) with
  | none =>
    change (bstFind _ _ _).map Prod.snd = some r at hFound
    rw [hBst] at hFound; cases hFound
  | some p =>
    change (bstFind _ _ _).map Prod.snd = some r at hFound
    rw [hBst] at hFound; simp only [Option.map_some, Option.some.injEq] at hFound
    have ⟨hMem, hCmp⟩ := bstFind_ofSorted_sound _ _ _ _ hBst
    have hInPairs := (mem_mergeSort _ _ _).mp
      (mem_dedupFirstByKey_imp (fun p : RecordId × CTRRecord => p.1.chars) _ hMem)
    obtain ⟨r0, hr0, hEqPair⟩ := List.mem_map.mp hInPairs
    rw [← hEqPair] at hFound hCmp
    dsimp only at hFound hCmp
    subst hFound
    exact ⟨hr0, (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp hCmp)).symm⟩

theorem docIndex_lookupRecord_complete (records : List CTRRecord) (clusters : List CitationCluster)
    (hNd : (records.map CTRRecord.id).Nodup) (r : CTRRecord) (hr : r ∈ records) :
    (buildDocIndex records clusters).lookupRecord r.id = some r := by
  unfold DocIndex.lookupRecord buildDocIndex buildRecordMap
  dsimp only
  have hFstNd : ((records.map fun x => (x.id, x)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hNd
  exact recordMap_lookup_complete (records.map fun x => (x.id, x)) hFstNd r.id r
    (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem docIndex_suffix_context (records : List CTRRecord) (clusters : List CitationCluster)
    (hNd : (records.map CTRRecord.id).Nodup) :
    let idx := buildDocIndex records clusters
    ∃ sorted : List SuffixWorkItem,
      isSortedBy (fun a b => cmpCharListPair a.collKey b.collKey) sorted = true ∧
      (sorted.map SuffixWorkItem.recordId).Nodup ∧
      (∀ r ∈ records, includeInBibliography r = true →
        ∃ it ∈ sorted, it.recordId = r.id ∧ it.collKey = docCollisionKey idx.leadInitKeys r) ∧
      (∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
        it.collKey = docCollisionKey idx.leadInitKeys r) ∧
      (∀ rid, idx.suffixFor rid =
        match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
            rid.chars (buildSuffixMapBy SuffixWorkItem.collKey SuffixWorkItem.recordId sorted).1 with
        | some (_, suf) => suf
        | none => none) := by
  dsimp only
  let idx := buildDocIndex records clusters
  let items := buildSuffixWorkItems idx.leadInitKeys idx.firstCitedMap records
  refine ⟨mergeSort cmpSuffixWorkItem items, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  . exact isSortedBy_of_lex_fst _ _ _ (mergeSort_sorted cmpSuffixWorkItem cmpSuffixWorkItem_asymm items)
  . exact ((mergeSort_perm _ items).map SuffixWorkItem.recordId).nodup_iff.mpr
      (buildSuffixWorkItems_nodup idx.leadInitKeys idx.firstCitedMap records hNd)
  . intro r hr hInc
    exact ⟨{ collKey := docCollisionKey idx.leadInitKeys r, firstIdx := _, sortKey := makeSortKey r, recordId := r.id },
      (mem_mergeSort _ _ _).mpr (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, rfl⟩), rfl, rfl⟩
  . intro it hit
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((mem_mergeSort _ _ _).mp hit)
    have ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
    exact ⟨r, hrMem, hInc, rfl, rfl⟩

private theorem docIndex_group_len (records : List CTRRecord)
    (leadTree : BST (List Char × List Char)) (sorted : List SuffixWorkItem)
    (hNd : (records.map CTRRecord.id).Nodup) (hSortNd : (sorted.map SuffixWorkItem.recordId).Nodup)
    (hFwd : ∀ r ∈ records, includeInBibliography r = true →
      ∃ it ∈ sorted, it.recordId = r.id ∧ it.collKey = docCollisionKey leadTree r)
    (hBwd : ∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
      it.collKey = docCollisionKey leadTree r)
    (k : List Char × List Char) :
    (sorted.filter (fun it => it.collKey == k)).length =
    ((records.filter includeInBibliography).filter (fun r => docCollisionKey leadTree r == k)).length :=
  filter_length_eq_by_id SuffixWorkItem.recordId CTRRecord.id sorted (records.filter includeInBibliography)
    (fun it => it.collKey == k) (fun r => docCollisionKey leadTree r == k) hSortNd
    (((List.filter_sublist (l := records)).map CTRRecord.id).nodup hNd)
    (fun it hit hk => by
      obtain ⟨r, hr, hInc, hid, hkr⟩ := hBwd it hit
      exact ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, by rwa [← hkr], hid.symm⟩)
    (fun r hr hk => by
      obtain ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
      obtain ⟨it, hit, hid, hkr⟩ := hFwd r hrMem hInc
      exact ⟨it, hit, by rwa [hkr], hid⟩)

theorem docIndex_suffixFor_excluded_none (records : List CTRRecord) (clusters : List CitationCluster)
    (hNd : (records.map CTRRecord.id).Nodup) (r : CTRRecord) (hr : r ∈ records)
    (hExcl : includeInBibliography r = false) :
    (buildDocIndex records clusters).suffixFor r.id = none := by
  obtain ⟨_, _, _, _, hBwd, hEq⟩ := docIndex_suffix_context records clusters hNd
  rw [hEq r.id]
  apply suffixMap_missing_none
  intro it hit hid
  obtain ⟨r', hr', hInc', hid', _⟩ := hBwd it hit
  have hEqRec := nodup_eq_of_map_eq CTRRecord.id records hNd hr' hr (hid'.symm.trans hid)
  subst hEqRec; rw [hExcl] at hInc'; cases hInc'

theorem docIndex_suffixFor_agrees_with_group_assign (records : List CTRRecord)
    (clusters : List CitationCluster) (hNd : (records.map CTRRecord.id).Nodup)
    (r : CTRRecord) (hr : r ∈ records) (hInc : includeInBibliography r = true) :
    let idx := buildDocIndex records clusters
    ∃ sorted : List SuffixWorkItem,
      let grp := sorted.filter (fun it => it.collKey == docCollisionKey idx.leadInitKeys r)
      (r.id, idx.suffixFor r.id) ∈ (assignGroupSuffixesBy SuffixWorkItem.recordId grp).1 := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, _, hEq⟩ := docIndex_suffix_context records clusters hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  obtain ⟨suf, hFind, hInGrp⟩ :=
    suffixMap_lookup_group cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_trans
      SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  refine ⟨sorted, ?_⟩
  have hSuf : (buildDocIndex records clusters).suffixFor r.id = suf := by rw [hEq r.id, ← hid, hFind]
  rw [hSuf, ← hid, ← hk]; exact hInGrp

theorem docIndex_suffixFor_singleton_none (records : List CTRRecord)
    (clusters : List CitationCluster) (hNd : (records.map CTRRecord.id).Nodup)
    (r : CTRRecord) (hr : r ∈ records) (hInc : includeInBibliography r = true)
    (hSingle : ((records.filter includeInBibliography).filter
      (fun x => docCollisionKey (buildDocIndex records clusters).leadInitKeys x ==
                docCollisionKey (buildDocIndex records clusters).leadInitKeys r)).length ≤ 1) :
    (buildDocIndex records clusters).suffixFor r.id = none := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := docIndex_suffix_context records clusters hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  rw [hEq r.id, ← hid]
  apply suffixMap_singleton_none cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  rw [hk, docIndex_group_len records _ sorted hNd hSortNd hFwd hBwd]
  exact hSingle

theorem docIndex_suffixFor_unique_in_group (records : List CTRRecord)
    (clusters : List CitationCluster) (hNd : (records.map CTRRecord.id).Nodup)
    (r1 r2 : CTRRecord) (hr1 : r1 ∈ records) (hr2 : r2 ∈ records)
    (hInc1 : includeInBibliography r1 = true) (hInc2 : includeInBibliography r2 = true)
    (hSameKey : docCollisionKey (buildDocIndex records clusters).leadInitKeys r1 =
                docCollisionKey (buildDocIndex records clusters).leadInitKeys r2)
    (hNeId : r1.id ≠ r2.id)
    (hSmall : ((records.filter includeInBibliography).filter
      (fun x => docCollisionKey (buildDocIndex records clusters).leadInitKeys x ==
                docCollisionKey (buildDocIndex records clusters).leadInitKeys r1)).length ≤ 26) :
    ((buildDocIndex records clusters).suffixFor r1.id).isSome = true ∧
    ((buildDocIndex records clusters).suffixFor r2.id).isSome = true ∧
    (buildDocIndex records clusters).suffixFor r1.id ≠
      (buildDocIndex records clusters).suffixFor r2.id := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := docIndex_suffix_context records clusters hNd
  obtain ⟨it1, hit1, hid1, hk1⟩ := hFwd r1 hr1 hInc1
  obtain ⟨it2, hit2, hid2, hk2⟩ := hFwd r2 hr2 hInc2
  have hRes := suffixMap_group_unique cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd
    it1 it2 hit1 hit2 (hk1.trans (hSameKey.trans hk2.symm)) (by rw [hid1, hid2]; exact hNeId)
    (by rw [hk1, docIndex_group_len records _ sorted hNd hSortNd hFwd hBwd]; exact hSmall)
  rw [hEq r1.id, hEq r2.id, ← hid1, ← hid2]
  exact hRes

end CampCite.CTR13.Proofs
