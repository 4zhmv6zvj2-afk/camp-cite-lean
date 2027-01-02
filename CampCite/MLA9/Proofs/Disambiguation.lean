import CampCite.Core.OrderProofs
import CampCite.Core.SuffixProofs
import CampCite.MLA9.Ch06_Disambiguate
import CampCite.MLA9.Proofs.DisambigHelpers

namespace CampCite.MLA9.Proofs

open CampCite.Core
open CampCite.MLA9
open CampCite.MLA9.Ch05_Authors

/-- MLA 9th §6.7 level 2 escalation: same surname + same first initial + different given name → `.fullGivenName`. -/
theorem disambigLevel_fullGivenName_of_same_surname_and_init (records : List MLARecord)
    (r1 r2 : MLARecord) (p1 p2 : Person) (ch : Char)
    (h1 : r1 ∈ records) (h2 : r2 ∈ records)
    (hInc1 : includeInWorksCited r1 = true) (hInc2 : includeInWorksCited r2 = true)
    (hLead1 : leadStandardPerson? r1 = some p1) (hLead2 : leadStandardPerson? r2 = some p2)
    (hSur : foldSortChars p1.surname.chars = foldSortChars p2.surname.chars)
    (hInit1 : firstInitialChar? p1 = some ch) (hInit2 : firstInitialChar? p2 = some ch)
    (hDiffGiven : fullGivenKey p1 ≠ fullGivenKey p2)
    (hNorm1 : normalizePersonMLA p1 = p1) :
    (buildMLADocIndex records).disambigLevel p1 = .fullGivenName := by
  have hMem1 : ((foldSortChars p1.surname.chars, some ch), fullGivenKey p1) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r then none
        else match leadStandardPerson? r with
          | none => none
          | some p => match firstInitialChar? p with
            | none => none
            | some ch => some ((foldSortChars p.surname.chars, some ch), fullGivenKey p)) :=
    List.mem_filterMap.mpr ⟨r1, h1, by simp [hInc1, hLead1, hInit1]⟩
  have hMem2 : ((foldSortChars p1.surname.chars, some ch), fullGivenKey p2) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r then none
        else match leadStandardPerson? r with
          | none => none
          | some p => match firstInitialChar? p with
            | none => none
            | some ch => some ((foldSortChars p.surname.chars, some ch), fullGivenKey p)) :=
    List.mem_filterMap.mpr ⟨r2, h2, by simp [hInc2, hLead2, hInit2, hSur]⟩
  have hFindFull : (bstFind cmpSurnameInit (surnameInitKey p1) (buildFullNameKeys records)).isSome = true := by
    have hKey : surnameInitKey p1 = (foldSortChars p1.surname.chars, some ch) := by
      simp [surnameInitKey, hInit1]
    rw [hKey]
    exact bstFind_differing_complete cmpSurnameInit cmpCharList
      cmpSurnameInit_eq_iff cmpSurnameInit_asymm cmpSurnameInit_trans cmpCharList_asymm
      _ (foldSortChars p1.surname.chars, some ch) (fullGivenKey p1) (fullGivenKey p2)
      hMem1 hMem2 hDiffGiven
  unfold MLADocIndex.disambigLevel buildMLADocIndex disambigLevelInTrees
  dsimp only
  rw [hNorm1, hFindFull]
  rfl

/-- MLA 9th §6.7 level 1 escalation: same surname + different given name never collapses to `.surnameOnly`. -/
theorem disambigLevel_ne_surnameOnly_of_same_surname_diff_given (records : List MLARecord)
    (r1 r2 : MLARecord) (p1 p2 : Person)
    (h1 : r1 ∈ records) (h2 : r2 ∈ records)
    (hInc1 : includeInWorksCited r1 = true) (hInc2 : includeInWorksCited r2 = true)
    (hLead1 : leadStandardPerson? r1 = some p1) (hLead2 : leadStandardPerson? r2 = some p2)
    (hSur : foldSortChars p1.surname.chars = foldSortChars p2.surname.chars)
    (hDiffGiven : fullGivenKey p1 ≠ fullGivenKey p2)
    (hNorm1 : normalizePersonMLA p1 = p1) :
    (buildMLADocIndex records).disambigLevel p1 ≠ .surnameOnly := by
  have hMem1 : (foldSortChars p1.surname.chars, fullGivenKey p1) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r then none
        else match leadStandardPerson? r with
          | none => none
          | some p => some (foldSortChars p.surname.chars, fullGivenKey p)) :=
    List.mem_filterMap.mpr ⟨r1, h1, by simp [hInc1, hLead1]⟩
  have hMem2 : (foldSortChars p1.surname.chars, fullGivenKey p2) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r then none
        else match leadStandardPerson? r with
          | none => none
          | some p => some (foldSortChars p.surname.chars, fullGivenKey p)) :=
    List.mem_filterMap.mpr ⟨r2, h2, by simp [hInc2, hLead2, hSur]⟩
  have hFindInit : (bstFind cmpCharList (foldSortChars p1.surname.chars) (buildInitSurnames records)).isSome = true :=
    bstFind_differing_complete cmpCharList cmpCharList
      cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans cmpCharList_asymm
      _ (foldSortChars p1.surname.chars) (fullGivenKey p1) (fullGivenKey p2) hMem1 hMem2 hDiffGiven
  unfold MLADocIndex.disambigLevel buildMLADocIndex disambigLevelInTrees
  dsimp only
  rw [hNorm1, hFindInit]
  split <;> decide

/-- MLA 9th §6.7: unique surname without colliding authors stays `.surnameOnly`. -/
theorem disambigLevel_surnameOnly_of_no_surname_collision (records : List MLARecord) (p : Person)
    (hNoColl : ∀ r1 ∈ records, ∀ r2 ∈ records,
      includeInWorksCited r1 = true → includeInWorksCited r2 = true →
      ∀ p1 p2, leadStandardPerson? r1 = some p1 → leadStandardPerson? r2 = some p2 →
      foldSortChars p1.surname.chars = foldSortChars (normalizePersonMLA p).surname.chars →
      foldSortChars p2.surname.chars = foldSortChars (normalizePersonMLA p).surname.chars →
      fullGivenKey p1 = fullGivenKey p2) :
    (buildMLADocIndex records).disambigLevel p = .surnameOnly := by
  unfold MLADocIndex.disambigLevel buildMLADocIndex disambigLevelInTrees
  dsimp only
  have hNotFull : (bstFind cmpSurnameInit (surnameInitKey (normalizePersonMLA p))
      (buildFullNameKeys records)).isSome = false := by
    cases h : (bstFind cmpSurnameInit (surnameInitKey (normalizePersonMLA p))
        (buildFullNameKeys records)).isSome
    . rfl
    . exfalso
      unfold buildFullNameKeys at h
      obtain ⟨v1, v2, hv1, hv2, hNe⟩ := bstFind_differing_sound cmpSurnameInit cmpCharList
        cmpSurnameInit_eq_iff _ _ h
      obtain ⟨r1, hr1, hm1⟩ := List.mem_filterMap.mp hv1
      obtain ⟨r2, hr2, hm2⟩ := List.mem_filterMap.mp hv2
      split at hm1
      . cases hm1
      . rename_i hInc1
        have hInc1' : includeInWorksCited r1 = true := by simpa using hInc1
        cases hl1 : leadStandardPerson? r1 with
        | none => simp [hl1] at hm1
        | some p1 =>
          simp only [hl1] at hm1
          cases hi1 : firstInitialChar? p1 with
          | none => simp [hi1] at hm1
          | some c1 =>
            simp only [hi1, Option.some.injEq, Prod.mk.injEq] at hm1
            split at hm2
            . cases hm2
            . rename_i hInc2
              have hInc2' : includeInWorksCited r2 = true := by simpa using hInc2
              cases hl2 : leadStandardPerson? r2 with
              | none => simp [hl2] at hm2
              | some p2 =>
                simp only [hl2] at hm2
                cases hi2 : firstInitialChar? p2 with
                | none => simp [hi2] at hm2
                | some c2 =>
                  simp only [hi2, Option.some.injEq, Prod.mk.injEq] at hm2
                  have hEq := hNoColl r1 hr1 r2 hr2 hInc1' hInc2' p1 p2 hl1 hl2
                    (congrArg Prod.fst hm1.1) (congrArg Prod.fst hm2.1)
                  rw [hm1.2, hm2.2] at hEq
                  exact hNe hEq
  have hNotInit : (bstFind cmpCharList (foldSortChars (normalizePersonMLA p).surname.chars)
      (buildInitSurnames records)).isSome = false := by
    cases h : (bstFind cmpCharList (foldSortChars (normalizePersonMLA p).surname.chars)
        (buildInitSurnames records)).isSome
    . rfl
    . exfalso
      unfold buildInitSurnames at h
      obtain ⟨v1, v2, hv1, hv2, hNe⟩ := bstFind_differing_sound cmpCharList cmpCharList
        cmpCharList_eq_iff _ _ h
      obtain ⟨r1, hr1, hm1⟩ := List.mem_filterMap.mp hv1
      obtain ⟨r2, hr2, hm2⟩ := List.mem_filterMap.mp hv2
      split at hm1
      . cases hm1
      . rename_i hInc1
        have hInc1' : includeInWorksCited r1 = true := by simpa using hInc1
        cases hl1 : leadStandardPerson? r1 with
        | none => simp [hl1] at hm1
        | some p1 =>
          simp only [hl1, Option.some.injEq, Prod.mk.injEq] at hm1
          split at hm2
          . cases hm2
          . rename_i hInc2
            have hInc2' : includeInWorksCited r2 = true := by simpa using hInc2
            cases hl2 : leadStandardPerson? r2 with
            | none => simp [hl2] at hm2
            | some p2 =>
              simp only [hl2, Option.some.injEq, Prod.mk.injEq] at hm2
              have hEq := hNoColl r1 hr1 r2 hr2 hInc1' hInc2' p1 p2 hl1 hl2 hm1.1 hm2.1
              rw [hm1.2, hm2.2] at hEq
              exact hNe hEq
  rw [hNotFull, hNotInit]
  rfl

theorem mlaDocIndex_isDupInTree_false_of_nodup (records : List MLARecord)
    (hNd : (records.map MLARecord.id).Nodup) (rid : RecordId) :
    isDupInTree (buildDuplicateIds records) rid = false := by
  unfold isDupInTree buildDuplicateIds
  dsimp only
  rw [collectAdjacentDups_eq_nil_of_nodup _ (nodup_mergeSort cmpCharList (nodup_map_chars MLARecord.id records hNd))]
  simp [dedupFirstByKey, bstOfSorted, takeBSTAux, bstFind]

/-- MLA 9th §6.8: two distinct works sharing the same post-§6.7 author label trigger title disambiguation. -/
theorem needsTitleDisambig_of_two_works_same_author (records : List MLARecord)
    (hNd : (records.map MLARecord.id).Nodup)
    (r1 r2 : MLARecord) (lbl : CleanText)
    (h1 : r1 ∈ records) (h2 : r2 ∈ records)
    (hInc1 : includeInWorksCited r1 = true) (hInc2 : includeInWorksCited r2 = true)
    (hNeId : r1.id ≠ r2.id)
    (hLbl1 : (buildMLADocIndex records).inTextAuthorLabel r1 = some lbl)
    (hLbl2 : (buildMLADocIndex records).inTextAuthorLabel r2 = some lbl) :
    (buildMLADocIndex records).needsTitleDisambig r1 = true := by
  unfold MLADocIndex.needsTitleDisambig
  rw [hLbl1]
  unfold buildMLADocIndex buildMultiWorkAuthorKeys
  dsimp only
  have hNoDup1 := mlaDocIndex_isDupInTree_false_of_nodup records hNd r1.id
  have hNoDup2 := mlaDocIndex_isDupInTree_false_of_nodup records hNd r2.id
  have hLbl1' : inTextAuthorLabelWith (buildFullNameKeys records) (buildInitSurnames records) r1 = some lbl :=
    hLbl1
  have hLbl2' : inTextAuthorLabelWith (buildFullNameKeys records) (buildInitSurnames records) r2 = some lbl :=
    hLbl2
  have hMem1 : (foldSortChars lbl.chars, r1.id.chars) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r || isDupInTree (buildDuplicateIds records) r.id then none
        else (inTextAuthorLabelWith (buildFullNameKeys records) (buildInitSurnames records) r).map
          fun l => (foldSortChars l.chars, r.id.chars)) :=
    List.mem_filterMap.mpr ⟨r1, h1, by simp [hInc1, hNoDup1, hLbl1']⟩
  have hMem2 : (foldSortChars lbl.chars, r2.id.chars) ∈
      records.filterMap (fun r =>
        if !includeInWorksCited r || isDupInTree (buildDuplicateIds records) r.id then none
        else (inTextAuthorLabelWith (buildFullNameKeys records) (buildInitSurnames records) r).map
          fun l => (foldSortChars l.chars, r.id.chars)) :=
    List.mem_filterMap.mpr ⟨r2, h2, by simp [hInc2, hNoDup2, hLbl2']⟩
  have hNeChars : r1.id.chars ≠ r2.id.chars := fun hEq => hNeId (cleanText_eq_of_chars hEq)
  exact bstFind_differing_complete cmpCharList cmpCharList
    cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans cmpCharList_asymm
    _ (foldSortChars lbl.chars) r1.id.chars r2.id.chars hMem1 hMem2 hNeChars

theorem mlaDocIndex_lookupRecord_sound (records : List MLARecord)
    (rid : RecordId) (r : MLARecord)
    (hFound : (buildMLADocIndex records).lookupRecord rid = some r) :
    r ∈ records ∧ r.id = rid := by
  unfold MLADocIndex.lookupRecord buildMLADocIndex buildRecordMap at hFound
  dsimp only at hFound
  have hMem := recordMap_lookup_sound _ rid r hFound
  obtain ⟨r0, hr0, hfm⟩ := List.mem_filterMap.mp hMem
  split at hfm
  . cases hfm
  . injection hfm with hEq
    injection hEq with hId hRec
    subst hRec
    exact ⟨hr0, hId⟩

theorem mlaDocIndex_lookupRecord_complete (records : List MLARecord)
    (hNd : (records.map MLARecord.id).Nodup) (r : MLARecord) (hr : r ∈ records) :
    (buildMLADocIndex records).lookupRecord r.id = some r := by
  unfold MLADocIndex.lookupRecord buildMLADocIndex buildRecordMap
  dsimp only
  have hNoDup := mlaDocIndex_isDupInTree_false_of_nodup records hNd
  have hPairsEq : (records.filterMap fun x =>
      if isDupInTree (buildDuplicateIds records) x.id then none else some (x.id, x)) =
      records.map fun x => (x.id, x) := by simp [hNoDup]
  rw [hPairsEq]
  have hFstNd : ((records.map fun x => (x.id, x)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hNd
  exact recordMap_lookup_complete (records.map fun x => (x.id, x)) hFstNd r.id r
    (List.mem_map.mpr ⟨r, hr, rfl⟩)

end CampCite.MLA9.Proofs
