import CampCite.HarvardAU.Plan
import CampCite.HarvardAU.Proofs.SortOrder

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

theorem suffixChar?_lt_26_isSome (i : Nat) (h : i < 26) :
    (suffixChar? i).isSome = true := by
  simp [suffixChar?, Core.suffixChar?, h]

theorem suffixChar?_ge_26_isNone (i : Nat) (h : i ≥ 26) :
    suffixChar? i = none := by
  have hNot : ¬(i < 26) := by omega
  simp [suffixChar?, Core.suffixChar?, hNot]

theorem suffixChar_injective (i j : Nat) (hi : i < 26) (hj : j < 26)
    (hEq : suffixChar i = suffixChar j) : i = j :=
  coreSuffixChar_injective i j hi hj hEq

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char := parts.flatMap String.toList

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def docYearSuffixes : HarvardAUDocument :=
  { records :=
      [ { id := c "d2", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (c "Beta"), .plainWord (c "waves")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d1", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (c "Alpha"), .plainWord (c "waves")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d_nd2", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .noDate,
          title := { tokens := [.plainWord (c "Second"), .plainWord (c "notes")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d_nd1", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .noDate,
          title := { tokens := [.plainWord (c "First"), .plainWord (c "notes")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") } ]
    clusters :=
      [ { id := c "cl_suf", mode := .parenthetical,
          items := [{ recordId := c "d2" }, { recordId := c "d_nd2" },
                    { recordId := c "d1" }, { recordId := c "d_nd1" }] } ] }

theorem unsw_year_suffix_determinism_and_collapse :
    ((planDocument docYearSuffixes).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (ch ["(Dawkins 2018a, 2018b, n.d.a, n.d.b)"]) := rfl

private def docSameSurname : HarvardAUDocument :=
  { records :=
      [ { id := c "s_ja", harvardSection := .unsw_book, creators := [p "Smith" "J. A."],
          date := .published { year := 2021 },
          title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "winds")] },
          publisher := some (c "Fjord Press"), publisherPlace := some (c "Sydney") },
        { id := c "s_ak", harvardSection := .unsw_book, creators := [p "Smith" "A. K."],
          date := .published { year := 2019 },
          title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "currents")] },
          publisher := some (c "Fjord Press"), publisherPlace := some (c "Sydney") } ]
    clusters :=
      [ { id := c "c_par", mode := .parenthetical, items := [{ recordId := c "s_ja" }, { recordId := c "s_ak" }] },
        { id := c "c_nar", mode := .narrative, items := [{ recordId := c "s_ja" }, { recordId := c "s_ak" }] } ] }

theorem unsw_same_surname_spaced_initials :
    ((planDocument docSameSurname).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["(Smith, A K 2019; Smith, J A 2021)"], ch ["A K Smith (2019) and J A Smith (2021)"]] := rfl

private def docOrgAbbrev : HarvardAUDocument :=
  { records :=
      [ { id := c "org1", harvardSection := .unsw_report,
          creators := [.organisation { name := c "Australian Marine Institute", shortName := some (c "AMI") }],
          date := .published { year := 2023 },
          title := { tokens := [.plainWord (c "Reef"), .plainWord (c "census")] },
          publisher := some (c "Australian Marine Institute"), publisherPlace := some (c "Canberra") } ]
    clusters :=
      [ { id := c "o1", mode := .parenthetical, items := [{ recordId := c "org1" }] },
        { id := c "o2", mode := .parenthetical, items := [{ recordId := c "org1" }] },
        { id := c "o3", mode := .narrative, items := [{ recordId := c "org1" }] } ] }

theorem unsw_org_abbrev_first_vs_subsequent :
    ((planDocument docOrgAbbrev).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["(Australian Marine Institute 2023)"], ch ["(AMI 2023)"], ch ["AMI (2023)"]] := rfl

private def docEtAlCutoff : HarvardAUDocument :=
  { records :=
      [ { id := c "a3", harvardSection := .unsw_journal,
          creators := [p "Larsen" "K.", p "Green" "M.", p "Withers" "P."],
          date := .published { year := 2022 },
          title := { tokens := [.plainWord (c "Three"), .plainWord (c "authors")] },
          containerTitle := some { text := c "Ocean Review" } },
        { id := c "a4", harvardSection := .unsw_journal,
          creators := [p "Leeder" "S. R.", p "Patel" "A.", p "Chen" "L.", p "Nolan" "E."],
          date := .published { year := 2023 },
          title := { tokens := [.plainWord (c "Four"), .plainWord (c "authors")] },
          containerTitle := some { text := c "Ocean Review" } } ]
    clusters :=
      [ { id := c "c3p", mode := .parenthetical, items := [{ recordId := c "a3" }] },
        { id := c "c3n", mode := .narrative, items := [{ recordId := c "a3" }] },
        { id := c "c4p", mode := .parenthetical, items := [{ recordId := c "a4" }] },
        { id := c "c4n", mode := .narrative, items := [{ recordId := c "a4" }] } ] }

theorem unsw_four_author_et_al_cutoff :
    ((planDocument docEtAlCutoff).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ ch ["(Larsen, Green & Withers 2022)"], ch ["Larsen, Green and Withers (2022)"],
      ch ["(Leeder et al. 2023)"], ch ["Leeder et al. (2023)"] ] := rfl

-- Running-index (`HarvardAUDocIndex`) BST and suffix correctness proofs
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
  cases a <;> cases b <;>
    simp only [cmpCreatorCollKey, cmpCharList_asymm, lexOrd_lt_iff, lexOrd_gt_iff,
      cmpBool_asymm, cmpBool_eq_iff, cmpCharListList_asymm, cmpCharListList_eq_iff, cmpNat_lt_iff, cmpNat_gt_iff]
  all_goals try omega
  all_goals exact ⟨fun h => h.elim Or.inl (fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩),
                   fun h => h.elim Or.inl (fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩)⟩

private theorem cmpCreatorCollKey_trans (a b c : CreatorCollKey) :
    cmpCreatorCollKey a b = .lt → cmpCreatorCollKey b c = .lt → cmpCreatorCollKey a c = .lt := by
  cases a <;> cases b <;> cases c <;>
    simp only [cmpCreatorCollKey, lexOrd_lt_iff, cmpBool_eq_iff, cmpCharListList_eq_iff, cmpNat_lt_iff]
  all_goals first
    | (intro h1 h2; omega)
    | exact cmpCharList_trans _ _ _
    | (rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
       . exact Or.inl (cmpBool_trans _ _ _ h1 h2)
       . exact Or.inl h1
       . exact Or.inl h2
       . exact Or.inr ⟨rfl, cmpCharList_trans _ _ _ h1 h2⟩)
    | (rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
       . exact Or.inl (cmpCharListList_trans _ _ _ h1 h2)
       . exact Or.inl h1
       . exact Or.inl h2
       . exact Or.inr ⟨rfl, cmpBool_trans _ _ _ h1 h2⟩)

private theorem cmpCollKeyPair_eq_iff (a b : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .eq ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [lexOrd_eq_iff, cmpCreatorCollKey_eq_iff, cmpCharList_eq_iff]

private theorem cmpCollKeyPair_asymm (a b : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .lt ↔
    lexOrd (cmpCreatorCollKey b.1 a.1) (cmpCharList b.2 a.2) = .gt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [lexOrd_lt_iff, lexOrd_gt_iff,
    cmpCreatorCollKey_asymm a1 b1, cmpCreatorCollKey_eq_iff, cmpCharList_asymm a2 b2]
  exact ⟨fun h => h.elim Or.inl (fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩),
         fun h => h.elim Or.inl (fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩)⟩

private theorem cmpCollKeyPair_trans (a b c : CreatorCollKey × List Char) :
    lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2) = .lt →
    lexOrd (cmpCreatorCollKey b.1 c.1) (cmpCharList b.2 c.2) = .lt →
    lexOrd (cmpCreatorCollKey a.1 c.1) (cmpCharList a.2 c.2) = .lt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp only [lexOrd_lt_iff, cmpCreatorCollKey_eq_iff]
  rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
  . exact Or.inl (cmpCreatorCollKey_trans _ _ _ h1 h2)
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, cmpCharList_trans _ _ _ h1 h2⟩

private theorem cmpSuffixWorkItem_asymm (a b : SuffixWorkItem) :
    cmpSuffixWorkItem a b = .lt ↔ cmpSuffixWorkItem b a = .gt := by
  simp only [cmpSuffixWorkItem, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpCollKeyPair_asymm a.collKey b.collKey, cmpCollKeyPair_eq_iff,
    unswCompareKey_asymm a.sortKey b.sortKey, unswCompareKey_eq_iff,
    cmpCharList_asymm a.recordId.chars b.recordId.chars]
  constructor
  . rintro (h | ⟨h1, h | ⟨h2, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨h1.symm, Or.inl h⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h⟩⟩
  . rintro (h | ⟨h1, h | ⟨h2, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨h1.symm, Or.inl h⟩
    . exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h⟩⟩

theorem harvardAUDocIndex_isDupInTree_false_of_nodup (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (rid : RecordId) :
    isDupInTree (buildDuplicateIds records) rid = false := by
  unfold isDupInTree buildDuplicateIds
  dsimp only
  rw [collectAdjacentDups_eq_nil_of_nodup _ (nodup_mergeSort cmpCharList (nodup_map_chars HarvardAURecord.id records hNd))]
  simp [dedupFirstByKey, bstOfSorted, takeBSTAux, bstFind]

theorem harvardAUDocIndex_lookupRecord_sound (records : List HarvardAURecord)
    (rid : RecordId) (r : HarvardAURecord)
    (hFound : (buildHarvardAUDocIndex records).lookupRecord rid = some r) :
    r ∈ records ∧ r.id = rid := by
  unfold HarvardAUDocIndex.lookupRecord buildHarvardAUDocIndex buildRecordMap at hFound
  dsimp only at hFound
  let pairs := records.filterMap fun r =>
    if isDupInTree (buildDuplicateIds records) r.id then none else some (r.id, r)
  cases hBst : bstFind (fun k (e : RecordId × HarvardAURecord) => cmpCharList k e.1.chars) rid.chars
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
      (mem_dedupFirstByKey_imp (fun p : RecordId × HarvardAURecord => p.1.chars) _ hMem)
    obtain ⟨r0, hr0, hfm⟩ := List.mem_filterMap.mp hInPairs
    split at hfm
    . cases hfm
    . injection hfm with hEqPair
      rw [← hEqPair] at hFound hCmp
      dsimp only at hFound hCmp
      subst hFound
      exact ⟨hr0, (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp hCmp)).symm⟩

theorem harvardAUDocIndex_lookupRecord_complete (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (r : HarvardAURecord) (hr : r ∈ records) :
    (buildHarvardAUDocIndex records).lookupRecord r.id = some r := by
  unfold HarvardAUDocIndex.lookupRecord buildHarvardAUDocIndex buildRecordMap
  dsimp only
  have hNoDup := harvardAUDocIndex_isDupInTree_false_of_nodup records hNd
  have hPairsEq : (records.filterMap fun x =>
      if isDupInTree (buildDuplicateIds records) x.id then none else some (x.id, x)) =
      records.map fun x => (x.id, x) := by simp [hNoDup]
  rw [hPairsEq]
  have hFstNd : ((records.map fun x => (x.id, x)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hNd
  exact recordMap_lookup_complete (records.map fun x => (x.id, x)) hFstNd r.id r
    (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem harvardAUDocIndex_suffix_context (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) :
    let idx := buildHarvardAUDocIndex records
    ∃ sorted : List SuffixWorkItem,
      isSortedBy (fun a b => lexOrd (cmpCreatorCollKey a.collKey.1 b.collKey.1)
        (cmpCharList a.collKey.2 b.collKey.2)) sorted = true ∧
      (sorted.map SuffixWorkItem.recordId).Nodup ∧
      (∀ r ∈ records, includeInBibliography r = true →
        ∃ it ∈ sorted, it.recordId = r.id ∧ it.collKey = harvardAUCollisionKey idx.leadInitSurnames r) ∧
      (∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
        it.collKey = harvardAUCollisionKey idx.leadInitSurnames r) ∧
      (∀ rid, idx.suffixFor rid =
        match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
            rid.chars (buildSuffixMapBy SuffixWorkItem.collKey SuffixWorkItem.recordId sorted).1 with
        | some (_, suf) => suf
        | none => none) := by
  dsimp only
  let idx := buildHarvardAUDocIndex records
  let items := buildSuffixWorkItems idx.duplicateIds idx.leadInitSurnames
    (records.map fun r => (makeUNSWSortKey r, r))
  have hNoDup := harvardAUDocIndex_isDupInTree_false_of_nodup records hNd
  have hItemsEq : items = (records.filter includeInBibliography).map fun r =>
      { collKey := harvardAUCollisionKey idx.leadInitSurnames r
        sortKey := makeUNSWSortKey r, recordId := r.id } := by
    have hGen : ∀ (rs : List HarvardAURecord),
        buildSuffixWorkItems idx.duplicateIds idx.leadInitSurnames
          (rs.map fun r => (makeUNSWSortKey r, r)) =
        (rs.filter includeInBibliography).map fun r =>
          { collKey := harvardAUCollisionKey idx.leadInitSurnames r
            sortKey := makeUNSWSortKey r, recordId := r.id } := fun rs => by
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
          ({ collKey := harvardAUCollisionKey idx.leadInitSurnames r
             sortKey := makeUNSWSortKey r, recordId := r.id } : SuffixWorkItem)).map
            SuffixWorkItem.recordId = (records.filter includeInBibliography).map HarvardAURecord.id := by
        simp [List.map_map, Function.comp_def]
      rw [hMap]; exact ((List.filter_sublist (l := records)).map HarvardAURecord.id).nodup hNd
    exact ((mergeSort_perm _ items).map SuffixWorkItem.recordId).nodup_iff.mpr hItemsNd
  . intro r hr hInc
    refine ⟨{ collKey := harvardAUCollisionKey idx.leadInitSurnames r
              sortKey := makeUNSWSortKey r, recordId := r.id }, ?_, rfl, rfl⟩
    rw [mem_mergeSort, hItemsEq]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, rfl⟩
  . intro it hit
    rw [mem_mergeSort, hItemsEq] at hit
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hit
    obtain ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
    exact ⟨r, hrMem, hInc, rfl, rfl⟩

private theorem harvardAUDocIndex_group_len (records : List HarvardAURecord)
    (leadTree : BST (List Char)) (sorted : List SuffixWorkItem)
    (hNd : (records.map HarvardAURecord.id).Nodup) (hSortNd : (sorted.map SuffixWorkItem.recordId).Nodup)
    (hFwd : ∀ r ∈ records, includeInBibliography r = true →
      ∃ it ∈ sorted, it.recordId = r.id ∧ it.collKey = harvardAUCollisionKey leadTree r)
    (hBwd : ∀ it ∈ sorted, ∃ r ∈ records, includeInBibliography r = true ∧ it.recordId = r.id ∧
      it.collKey = harvardAUCollisionKey leadTree r)
    (k : CreatorCollKey × List Char) :
    (sorted.filter (fun it => it.collKey == k)).length =
    ((records.filter includeInBibliography).filter (fun r => harvardAUCollisionKey leadTree r == k)).length :=
  filter_length_eq_by_id SuffixWorkItem.recordId HarvardAURecord.id sorted (records.filter includeInBibliography)
    (fun it => it.collKey == k) (fun r => harvardAUCollisionKey leadTree r == k) hSortNd
    (((List.filter_sublist (l := records)).map HarvardAURecord.id).nodup hNd)
    (fun it hit hk => by
      obtain ⟨r, hr, hInc, hid, hkr⟩ := hBwd it hit
      exact ⟨r, List.mem_filter.mpr ⟨hr, hInc⟩, by rwa [← hkr], hid.symm⟩)
    (fun r hr hk => by
      obtain ⟨hrMem, hInc⟩ := List.mem_filter.mp hr
      obtain ⟨it, hit, hid, hkr⟩ := hFwd r hrMem hInc
      exact ⟨it, hit, by rwa [hkr], hid⟩)

theorem harvardAUDocIndex_suffixFor_excluded_none (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (r : HarvardAURecord) (hr : r ∈ records)
    (hExcl : includeInBibliography r = false) :
    (buildHarvardAUDocIndex records).suffixFor r.id = none := by
  obtain ⟨_, _, _, _, hBwd, hEq⟩ := harvardAUDocIndex_suffix_context records hNd
  rw [hEq r.id]; apply suffixMap_missing_none
  intro it hit hid
  obtain ⟨r', hr', hInc', hid', _⟩ := hBwd it hit
  have hEqRec := nodup_eq_of_map_eq HarvardAURecord.id records hNd hr' hr (hid'.symm.trans hid)
  subst hEqRec; rw [hExcl] at hInc'; cases hInc'

theorem harvardAUDocIndex_suffixFor_agrees_with_group_assign (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (r : HarvardAURecord) (hr : r ∈ records)
    (hInc : includeInBibliography r = true) :
    let idx := buildHarvardAUDocIndex records
    ∃ sorted : List SuffixWorkItem,
      let grp := sorted.filter (fun it => it.collKey == harvardAUCollisionKey idx.leadInitSurnames r)
      (r.id, idx.suffixFor r.id) ∈ (assignGroupSuffixesBy SuffixWorkItem.recordId grp).1 := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, _, hEq⟩ := harvardAUDocIndex_suffix_context records hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  obtain ⟨suf, hFind, hInGrp⟩ :=
    suffixMap_lookup_group (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
      cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
      SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  refine ⟨sorted, ?_⟩
  have hSuf : (buildHarvardAUDocIndex records).suffixFor r.id = suf := by rw [hEq r.id, ← hid, hFind]
  rw [hSuf, ← hid, ← hk]; exact hInGrp

theorem harvardAUDocIndex_suffixFor_singleton_none (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (r : HarvardAURecord) (hr : r ∈ records)
    (hInc : includeInBibliography r = true)
    (hSingle : ((records.filter includeInBibliography).filter
      (fun x => harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames x ==
                harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames r)).length ≤ 1) :
    (buildHarvardAUDocIndex records).suffixFor r.id = none := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := harvardAUDocIndex_suffix_context records hNd
  obtain ⟨it, hit, hid, hk⟩ := hFwd r hr hInc
  rw [hEq r.id, ← hid]
  apply suffixMap_singleton_none (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
    cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd it hit
  rw [hk, harvardAUDocIndex_group_len records _ sorted hNd hSortNd hFwd hBwd]
  exact hSingle

theorem harvardAUDocIndex_suffixFor_unique_in_group (records : List HarvardAURecord)
    (hNd : (records.map HarvardAURecord.id).Nodup) (r1 r2 : HarvardAURecord)
    (hr1 : r1 ∈ records) (hr2 : r2 ∈ records)
    (hInc1 : includeInBibliography r1 = true) (hInc2 : includeInBibliography r2 = true)
    (hSameKey : harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames r1 =
                harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames r2)
    (hNeId : r1.id ≠ r2.id)
    (hSmall : ((records.filter includeInBibliography).filter
      (fun x => harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames x ==
                harvardAUCollisionKey (buildHarvardAUDocIndex records).leadInitSurnames r1)).length ≤ 26) :
    ((buildHarvardAUDocIndex records).suffixFor r1.id).isSome = true ∧
    ((buildHarvardAUDocIndex records).suffixFor r2.id).isSome = true ∧
    (buildHarvardAUDocIndex records).suffixFor r1.id ≠
      (buildHarvardAUDocIndex records).suffixFor r2.id := by
  obtain ⟨sorted, hSort, hSortNd, hFwd, hBwd, hEq⟩ := harvardAUDocIndex_suffix_context records hNd
  obtain ⟨it1, hit1, hid1, hk1⟩ := hFwd r1 hr1 hInc1
  obtain ⟨it2, hit2, hid2, hk2⟩ := hFwd r2 hr2 hInc2
  have hRes := suffixMap_group_unique
    (fun a b => lexOrd (cmpCreatorCollKey a.1 b.1) (cmpCharList a.2 b.2))
    cmpCollKeyPair_eq_iff cmpCollKeyPair_trans
    SuffixWorkItem.collKey SuffixWorkItem.recordId sorted hSort hSortNd
    it1 it2 hit1 hit2 (hk1.trans (hSameKey.trans hk2.symm)) (by rw [hid1, hid2]; exact hNeId)
    (by rw [hk1, harvardAUDocIndex_group_len records _ sorted hNd hSortNd hFwd hBwd]; exact hSmall)
  rw [hEq r1.id, hEq r2.id, ← hid1, ← hid2]
  exact hRes

end CampCite.HarvardAU.Proofs