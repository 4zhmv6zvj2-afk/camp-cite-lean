import CampCite.Core.SuffixProofs
import CampCite.APA7.Plan
import CampCite.APA7.Proofs.SortOrder

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

theorem suffixChar?_lt_26_isSome (i : Nat) (h : i < 26) :
    (suffixChar? i).isSome = true :=
  Core.suffixChar?_lt_26_isSome i h

theorem suffixChar?_ge_26_isNone (i : Nat) (h : i ≥ 26) :
    suffixChar? i = none :=
  Core.suffixChar?_ge_26_isNone i h

theorem suffixChar_injective (i j : Nat) (hi : i < 26) (hj : j < 26)
    (hEq : suffixChar i = suffixChar j) : i = j :=
  coreSuffixChar_injective i j hi hj hEq

/-- APA 7th §8.18: `clampEtAlCount` never leaves exactly one remaining author behind `et al.`. -/
theorem clampEtAlCount_never_one_remaining (n rawK : Nat) :
    clampEtAlCount n rawK = n ∨ clampEtAlCount n rawK + 1 < n := by
  unfold clampEtAlCount
  by_cases h : min n rawK + 1 >= n
  . left; simp [h]
  . right; simp only [h, ↓reduceIte]; omega

theorem clampEtAlCount_le (n rawK : Nat) : clampEtAlCount n rawK ≤ n := by
  unfold clampEtAlCount
  by_cases h : min n rawK + 1 >= n
  . simp [h]
  . simp only [h, ↓reduceIte]; omega

private def docLeadInitAcrossYears : APADocument :=
  { records :=
      [ { id := cleanLit "s1", apaSection := .ch10_2_book, creators := [mkPerson "Smith" "J."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (cleanLit "Tidal"), .plainWord (cleanLit "notes")] },
          publisher := some (cleanLit "Fjord Press") },
        { id := cleanLit "s2", apaSection := .ch10_2_book, creators := [mkPerson "Smith" "A."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (cleanLit "Reef"), .plainWord (cleanLit "notes")] },
          publisher := some (cleanLit "Fjord Press") } ]
    clusters := [{ id := cleanLit "cl", mode := .parenthetical, items := [{ recordId := cleanLit "s1" }, { recordId := cleanLit "s2" }] }] }

theorem apa_lead_initials_across_years :
    ((planDocument docLeadInitAcrossYears).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (joinChars ["(A. Smith, 2024; J. Smith, 2018)"]) := by decide

private def docEtAlCollisions : APADocument :=
  { records :=
      [ { id := cleanLit "e3a", apaSection := .ch10_1_journal,
          creators := [mkPerson "Nolan" "E.", mkPerson "Silva" "T.", mkPerson "Brooks" "H."],
          date := .published { year := 2024 }, title := { tokens := [.plainWord (cleanLit "Alpha")] },
          containerTitle := some { text := cleanLit "Coastal Review" } },
        { id := cleanLit "e3b", apaSection := .ch10_1_journal,
          creators := [mkPerson "Nolan" "E.", mkPerson "Patel" "R.", mkPerson "Ortiz" "S."],
          date := .published { year := 2024 }, title := { tokens := [.plainWord (cleanLit "Beta")] },
          containerTitle := some { text := cleanLit "Coastal Review" } },
        { id := cleanLit "e4a", apaSection := .ch10_1_journal,
          creators := [mkPerson "Kim" "D.", mkPerson "Sato" "K.", mkPerson "Lee" "M.", mkPerson "Park" "J."],
          date := .published { year := 2024 }, title := { tokens := [.plainWord (cleanLit "Delta")] },
          containerTitle := some { text := cleanLit "Coastal Review" } },
        { id := cleanLit "e4b", apaSection := .ch10_1_journal,
          creators := [mkPerson "Kim" "D.", mkPerson "Chen" "L.", mkPerson "Wu" "P.", mkPerson "Zhao" "Q."],
          date := .published { year := 2024 }, title := { tokens := [.plainWord (cleanLit "Gamma")] },
          containerTitle := some { text := cleanLit "Coastal Review" } } ]
    clusters :=
      [ { id := cleanLit "c3", mode := .parenthetical, items := [{ recordId := cleanLit "e3a" }] },
        { id := cleanLit "c4", mode := .parenthetical, items := [{ recordId := cleanLit "e4a" }] } ] }

theorem apa_et_al_collision_expansion :
    ((planDocument docEtAlCollisions).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [joinChars ["(Nolan, Silva, & Brooks, 2024)"], joinChars ["(Kim, Sato, et al., 2024)"]] := by decide

private def docSuffixOrder : APADocument :=
  { records :=
      [ { id := cleanLit "b", apaSection := .ch10_2_book, creators := [mkPerson "Smith" "J."],
          date := .published { year := 2020 },
          title := { tokens := [.plainWord (cleanLit "Zonal"), .plainWord (cleanLit "drift")] },
          publisher := some (cleanLit "North Press") },
        { id := cleanLit "a", apaSection := .ch10_2_book, creators := [mkPerson "Smith" "J."],
          date := .published { year := 2020 },
          title := { tokens := [.plainWord (cleanLit "Alpha"), .plainWord (cleanLit "drift")] },
          publisher := some (cleanLit "North Press") } ]
    clusters := [{ id := cleanLit "cl", mode := .parenthetical, items := [{ recordId := cleanLit "b" }, { recordId := cleanLit "a" }] }] }

theorem apa_suffix_alphabetical_order :
    ((planDocument docSuffixOrder).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (joinChars ["(Smith, 2020a, 2020b)"]) := by decide

private def docGroupAbbrev : APADocument :=
  { records :=
      [ { id := cleanLit "g1", apaSection := .ch10_2_book,
          creators := [.organisation { name := cleanLit "World Health Organization", shortName := some (cleanLit "WHO") }],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (cleanLit "Health"), .plainWord (cleanLit "report")] },
          publisher := some (cleanLit "World Health Organization") } ]
    clusters :=
      [ { id := cleanLit "n1", mode := .narrative, items := [{ recordId := cleanLit "g1" }] },
        { id := cleanLit "n2", mode := .narrative, items := [{ recordId := cleanLit "g1" }] } ] }

theorem apa_group_abbrev_narrative_intro_and_subsequent :
    ((planDocument docGroupAbbrev).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [joinChars ["World Health Organization (WHO, 2024)"], joinChars ["WHO (2024)"]] := by decide

private def docNoAuthorShorten : APADocument :=
  { records :=
      [ { id := cleanLit "na1", apaSection := .ch10_1_journal, date := .published { year := 2024 },
          title := { tokens :=
            [.plainWord (cleanLit "Long"), .plainWord (cleanLit "study"), .plainWord (cleanLit "of"),
             .plainWord (cleanLit "ocean"), .plainWord (cleanLit "wave"), .plainWord (cleanLit "dynamics"),
             .punct (cleanLit ":"), .plainWord (cleanLit "A"), .plainWord (cleanLit "survey")] },
          containerTitle := some { text := cleanLit "Ocean Review" } } ]
    clusters := [{ id := cleanLit "cl", mode := .parenthetical, items := [{ recordId := cleanLit "na1" }] }] }

theorem apa_no_author_title_shortening :
    ((planDocument docNoAuthorShorten).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (joinChars ["(\"Long Study of Ocean,\" 2024)"]) := by decide

private theorem cmpBool_eq_iff (a b : Bool) : cmpBool a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpBool]

private theorem cmpBool_asymm (a b : Bool) : cmpBool a b = .lt ↔ cmpBool b a = .gt := by
  cases a <;> cases b <;> simp [cmpBool]

private theorem cmpBool_trans (a b c : Bool) :
    cmpBool a b = .lt → cmpBool b c = .lt → cmpBool a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp [cmpBool]

private theorem cmpCreatorCollKey_eq_iff (a b : CreatorCollKey) :
    cmpCreatorCollKey a b = .eq ↔ a = b := by
  cases a <;> cases b <;>
    simp [cmpCreatorCollKey, cmpCharList_eq_iff, cmpCharListList_eq_iff, cmpBool_eq_iff, lexOrd_eq_iff, cmpNat_eq_iff]

private theorem cmpCreatorCollKey_asymm (a b : CreatorCollKey) :
    cmpCreatorCollKey a b = .lt ↔ cmpCreatorCollKey b a = .gt := by
  cases a <;> cases b <;> simp only [cmpCreatorCollKey, cmpNat_lt_iff, cmpNat_gt_iff]
  all_goals first
    | omega
    | exact cmpCharList_asymm _ _
    | exact lexOrd_cmp_asymm cmpCharListList cmpCharListList_eq_iff cmpCharListList_asymm (cmpBool_asymm _ _)

private theorem cmpCreatorCollKey_trans (a b c : CreatorCollKey) :
    cmpCreatorCollKey a b = .lt → cmpCreatorCollKey b c = .lt → cmpCreatorCollKey a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp only [cmpCreatorCollKey, cmpNat_lt_iff]
  all_goals first
    | (intro h1 h2; omega)
    | exact cmpCharList_trans _ _ _
    | exact lexOrd_cmp_trans cmpCharListList cmpCharListList_eq_iff cmpCharListList_trans (cmpBool_trans _ _ _)

private theorem cmpCollKeyPair_eq_iff (a b : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .eq ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simpa [Prod.mk.injEq] using
    lexOrd_cmp_eq_iff cmpCreatorCollKey cmpCreatorCollKey_eq_iff (cmpCharList_eq_iff a2 b2)

private theorem cmpCollKeyPair_asymm (a b : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .lt ↔
    lexOrd (cmpCreatorCollKey b.1 a.1) (cmpCharList b.2 a.2) = .gt :=
  lexOrd_cmp_asymm cmpCreatorCollKey cmpCreatorCollKey_eq_iff cmpCreatorCollKey_asymm
    (cmpCharList_asymm a.2 b.2)

private theorem cmpCollKeyPair_trans (a b c : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .lt →
    lexOrd (cmpCreatorCollKey b.1 c.1) (cmpCharList b.2 c.2) = .lt →
    lexOrd (cmpCreatorCollKey a.1 c.1) (cmpCharList a.2 c.2) = .lt :=
  lexOrd_cmp_trans cmpCreatorCollKey cmpCreatorCollKey_eq_iff cmpCreatorCollKey_trans
    (cmpCharList_trans a.2 b.2 c.2)

private theorem cmpSuffixWorkItem_asymm (a b : SuffixWorkItem) :
    cmpSuffixWorkItem a b = .lt ↔ cmpSuffixWorkItem b a = .gt :=
  lexOrd_cmp_asymm (fun x y : CreatorCollKey × List Char =>
      lexOrd (cmpCreatorCollKey x.1 y.1) (cmpCharList x.2 y.2))
    cmpCollKeyPair_eq_iff cmpCollKeyPair_asymm
    (lexOrd_cmp_asymm apaCompareKey apaCompareKey_eq_iff apaCompareKey_asymm
      (cmpCharList_asymm a.recordId.chars b.recordId.chars))

theorem apaDocIndex_isDupInTree_false_of_nodup (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (rid : RecordId) :
    isDupInTree (buildDuplicateIds records) rid = false := by
  unfold isDupInTree buildDuplicateIds
  dsimp only
  rw [collectAdjacentDups_eq_nil_of_nodup _ (nodup_mergeSort cmpCharList (nodup_map_chars APARecord.id records hNd))]
  simp [dedupFirstByKey, bstOfSorted, takeBSTAux, bstFind]

theorem apaDocIndex_lookupRecord_sound (records : List APARecord)
    (rid : RecordId) (r : APARecord)
    (hFound : (buildAPADocIndex records).lookupRecord rid = some r) :
    r ∈ records ∧ r.id = rid := by
  unfold APADocIndex.lookupRecord buildAPADocIndex buildRecordMap at hFound
  dsimp only at hFound
  change (bstFind _ _ _).map Prod.snd = some r at hFound
  have hMem := recordMap_lookup_sound _ rid r hFound
  obtain ⟨r0, hr0, hfm⟩ := List.mem_filterMap.mp hMem
  split at hfm
  . cases hfm
  . injection hfm with hEq
    injection hEq with hId hRec
    subst hRec
    exact ⟨hr0, hId⟩

theorem apaDocIndex_lookupRecord_complete (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (r : APARecord) (hr : r ∈ records) :
    (buildAPADocIndex records).lookupRecord r.id = some r := by
  unfold APADocIndex.lookupRecord buildAPADocIndex buildRecordMap
  dsimp only
  have hNoDup := apaDocIndex_isDupInTree_false_of_nodup records hNd
  have hPairsEq : (records.filterMap fun x =>
      if isDupInTree (buildDuplicateIds records) x.id then none else some (x.id, x)) =
      records.map fun x => (x.id, x) := by simp [hNoDup]
  rw [hPairsEq]
  have hFstNd : ((records.map fun x => (x.id, x)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hNd
  exact recordMap_lookup_complete (records.map fun x => (x.id, x)) hFstNd r.id r
    (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem apaDocIndex_suffix_context (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) :
    let idx := buildAPADocIndex records
    ∃ sorted : List SuffixWorkItem,
      isSortedBy (fun a b => lexOrd (cmpCreatorCollKey a.collKey.1 b.collKey.1)
        (cmpCharList a.collKey.2 b.collKey.2)) sorted = true ∧
      (sorted.map SuffixWorkItem.recordId).Nodup ∧
      (∀ r ∈ records, includeInBibliography r = true →
        ∃ it ∈ sorted, it.recordId = r.id ∧
          it.collKey = apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r) ∧
      (∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
        it.collKey = apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r) ∧
      (∀ rid, idx.suffixFor rid =
        match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
            rid.chars (buildSuffixMapBy SuffixWorkItem.collKey SuffixWorkItem.recordId sorted).1 with
        | some (_, suf) => suf
        | none => none) := by
  dsimp only
  let idx := buildAPADocIndex records
  let items := buildSuffixWorkItems idx.duplicateIds idx.leadInitSurnames idx.etAlCountMap
    (records.map fun r => (makeAPASortKey r, r))
  have hNoDup := apaDocIndex_isDupInTree_false_of_nodup records hNd
  have hItemsEq : items = (records.filter includeInBibliography).map fun r =>
      { collKey := apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r
        sortKey := makeAPASortKey r, recordId := r.id } := by
    have hGen : ∀ (rs : List APARecord),
        buildSuffixWorkItems idx.duplicateIds idx.leadInitSurnames idx.etAlCountMap
          (rs.map fun r => (makeAPASortKey r, r)) =
        (rs.filter includeInBibliography).map fun r =>
          { collKey := apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r
            sortKey := makeAPASortKey r, recordId := r.id } := fun rs => by
      induction rs with
      | nil => rfl
      | cons x xs ih =>
        unfold buildSuffixWorkItems at ih ⊢
        have hxDup : isDupInTree idx.duplicateIds x.id = false := hNoDup x.id
        by_cases hi : includeInBibliography x = true
        . simp only [List.map_cons, List.filterMap_cons, hi, Bool.not_true, Bool.false_or,
            hxDup, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
        . have hif : includeInBibliography x = false := Bool.eq_false_iff.mpr hi
          simp only [List.map_cons, List.filterMap_cons, hif, Bool.not_false, Bool.true_or,
            ↓reduceIte, List.filter_cons, Bool.false_eq_true, ih]
    exact hGen records
  refine ⟨mergeSort cmpSuffixWorkItem items, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  . exact isSortedBy_of_lex_fst _ _ _ (mergeSort_sorted cmpSuffixWorkItem cmpSuffixWorkItem_asymm items)
  . have hItemsNd : (items.map SuffixWorkItem.recordId).Nodup := by
      rw [hItemsEq]
      have hMap : ((records.filter includeInBibliography).map fun r =>
          ({ collKey := apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r
             sortKey := makeAPASortKey r, recordId := r.id } : SuffixWorkItem)).map
            SuffixWorkItem.recordId = (records.filter includeInBibliography).map APARecord.id := by
        simp [List.map_map, Function.comp_def]
      rw [hMap]; exact ((List.filter_sublist (l := records)).map APARecord.id).nodup hNd
    exact ((mergeSort_perm _ items).map SuffixWorkItem.recordId).nodup_iff.mpr hItemsNd
  . intro r hr hInc
    refine ⟨{ collKey := apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r
              sortKey := makeAPASortKey r, recordId := r.id }, ?_, rfl, rfl⟩
    rw [mem_mergeSort, hItemsEq]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, rfl⟩
  . intro it hit
    rw [mem_mergeSort, hItemsEq] at hit
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hit
    obtain ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
    exact ⟨r, hrMem, hInc, rfl, rfl⟩

private theorem apaDocIndex_group_len (records : List APARecord)
    (leadTree : BST (List Char)) (etAlTree : BST (RecordId × Nat)) (sorted : List SuffixWorkItem)
    (hNd : (records.map APARecord.id).Nodup) (hSortNd : (sorted.map SuffixWorkItem.recordId).Nodup)
    (hFwd : ∀ r ∈ records, includeInBibliography r = true →
      ∃ it ∈ sorted, it.recordId = r.id ∧ it.collKey = apaCollisionKey leadTree etAlTree r)
    (hBwd : ∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
      it.collKey = apaCollisionKey leadTree etAlTree r)
    (k : CreatorCollKey × List Char) :
    (sorted.filter (fun it => it.collKey == k)).length =
    ((records.filter includeInBibliography).filter
      (fun r => apaCollisionKey leadTree etAlTree r == k)).length :=
  filter_length_eq_by_id SuffixWorkItem.recordId APARecord.id sorted (records.filter includeInBibliography)
    (fun it => it.collKey == k) (fun r => apaCollisionKey leadTree etAlTree r == k) hSortNd
    (((List.filter_sublist (l := records)).map APARecord.id).nodup hNd)
    (fun it hit hk => by
      obtain ⟨r, hr, hInc, hid, hkr⟩ := hBwd it hit
      exact ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, by rwa [← hkr], hid.symm⟩)
    (fun r hr hk => by
      obtain ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
      obtain ⟨it, hit, hid, hkr⟩ := hFwd r hrMem hInc
      exact ⟨it, hit, by rwa [hkr], hid⟩)

theorem apaDocIndex_suffixFor_excluded_none (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (r : APARecord) (hr : r ∈ records)
    (hExcl : includeInBibliography r = false) :
    (buildAPADocIndex records).suffixFor r.id = none := by
  obtain ⟨_, _, _, _, hBwd, hEq⟩ := apaDocIndex_suffix_context records hNd
  rw [hEq r.id]; apply suffixMap_missing_none
  intro it hit hid
  obtain ⟨r', hr', hInc', hid', _⟩ := hBwd it hit
  have hEqRec := nodup_eq_of_map_eq APARecord.id records hNd hr' hr (hid'.symm.trans hid)
  subst hEqRec; rw [hExcl] at hInc'; cases hInc'

theorem apaDocIndex_suffixFor_agrees_with_group_assign (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (r : APARecord) (hr : r ∈ records)
    (hInc : includeInBibliography r = true) :
    let idx := buildAPADocIndex records
    ∃ sorted : List SuffixWorkItem,
      let grp := sorted.filter (fun it =>
        it.collKey == apaCollisionKey idx.leadInitSurnames idx.etAlCountMap r)
      (r.id, idx.suffixFor r.id) ∈ (assignGroupSuffixesBy SuffixWorkItem.recordId grp).1 := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, _, hEq⟩ := apaDocIndex_suffix_context records hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  obtain ⟨suf, hFind, hInGrp⟩ :=
    suffixMap_lookup_group (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
      cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
      SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  refine ⟨sorted, ?_⟩
  have hSuf : (buildAPADocIndex records).suffixFor r.id = suf := by rw [hEq r.id, ← hid, hFind]
  rw [hSuf, ← hid, ← hk]; exact hInGrp

theorem apaDocIndex_suffixFor_singleton_none (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (r : APARecord) (hr : r ∈ records)
    (hInc : includeInBibliography r = true)
    (hSingle : ((records.filter includeInBibliography).filter
      (fun x => apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap x ==
                apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap r)).length ≤ 1) :
    (buildAPADocIndex records).suffixFor r.id = none := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := apaDocIndex_suffix_context records hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  rw [hEq r.id, ← hid]
  apply suffixMap_singleton_none (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
    cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  rw [hk, apaDocIndex_group_len records _ _ sorted hNd hSortNd hFwd hBwd]
  exact hSingle

theorem apaDocIndex_suffixFor_unique_in_group (records : List APARecord)
    (hNd : (records.map APARecord.id).Nodup) (r1 r2 : APARecord)
    (hr1 : r1 ∈ records) (hr2 : r2 ∈ records)
    (hInc1 : includeInBibliography r1 = true) (hInc2 : includeInBibliography r2 = true)
    (hSameKey : apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap r1 =
                apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap r2)
    (hNeId : r1.id ≠ r2.id)
    (hSmall : ((records.filter includeInBibliography).filter
      (fun x => apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap x ==
                apaCollisionKey (buildAPADocIndex records).leadInitSurnames
                  (buildAPADocIndex records).etAlCountMap r1)).length ≤ 26) :
    ((buildAPADocIndex records).suffixFor r1.id).isSome = true ∧
    ((buildAPADocIndex records).suffixFor r2.id).isSome = true ∧
    (buildAPADocIndex records).suffixFor r1.id ≠ (buildAPADocIndex records).suffixFor r2.id := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := apaDocIndex_suffix_context records hNd
  obtain ⟨it1, hit1, hid1, hk1⟩ := hFwd r1 hr1 hInc1
  obtain ⟨it2, hit2, hid2, hk2⟩ := hFwd r2 hr2 hInc2
  have hRes := suffixMap_group_unique
    (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
    cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd
    it1 it2 hit1 hit2 (hk1.trans (hSameKey.trans hk2.symm)) (by rw [hid1, hid2]; exact hNeId)
    (by rw [hk1, apaDocIndex_group_len records _ _ sorted hNd hSortNd hFwd hBwd]; exact hSmall)
  rw [hEq r1.id, hEq r2.id, ← hid1, ← hid2]
  exact hRes

end CampCite.APA7.Proofs