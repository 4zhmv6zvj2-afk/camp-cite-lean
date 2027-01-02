import CampCite.Core.OrderProofs
import CampCite.Core.SuffixProofs
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Proofs.Ordering

namespace CampCite.Chicago18.Proofs

open CampCite.Core
open CampCite.Chicago18

theorem cmpChicagoSuffixItem_asymm (a b : ChicagoSuffixItem) :
    cmpChicagoSuffixItem a b = .lt ↔ cmpChicagoSuffixItem b a = .gt :=
  lexOrd_cmp_asymm cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_asymm
    (lexOrd_cmp_asymm chicagoCompareKey chicagoCompareKey_eq_iff chicagoCompareKey_asymm
      (cmpCharList_asymm a.recordId.chars b.recordId.chars))

private theorem sortedItems_collKey_sorted (items : List ChicagoSuffixItem) :
    isSortedBy (fun a b => cmpCharListPair a.collKey b.collKey)
      (mergeSort cmpChicagoSuffixItem items) = true :=
  isSortedBy_of_lex_fst
    (fun a b : ChicagoSuffixItem => cmpCharListPair a.collKey b.collKey)
    (fun a b : ChicagoSuffixItem =>
      Core.lexOrd (chicagoCompareKey a.sortKey b.sortKey) (cmpCharList a.recordId.chars b.recordId.chars))
    (mergeSort cmpChicagoSuffixItem items)
    (mergeSort_sorted cmpChicagoSuffixItem cmpChicagoSuffixItem_asymm items)

private theorem buildAdSuffixItems_ids_nodup (dupTree : BST (List Char))
    (records : List Chicago18Record) (hNodup : (records.map Chicago18Record.id).Nodup) :
    let normRecs := records.map FormatNormalize.normalizeRecord
    let keyedAll := normRecs.map fun r => (makeChicagoSortKey r, r)
    ((buildAdSuffixItems dupTree keyedAll).map ChicagoSuffixItem.recordId).Nodup := by
  dsimp only
  have hSub : ∀ (ks : List (ChicagoSortKey × Chicago18Record)),
      List.Sublist ((buildAdSuffixItems dupTree ks).map ChicagoSuffixItem.recordId)
        (ks.map fun p => p.2.id) := by
    intro ks
    induction ks with
    | nil => exact List.Sublist.slnil
    | cons p rest ih =>
      unfold buildAdSuffixItems
      simp only [List.filterMap_cons]
      by_cases hSkip : (!includeInBibliography p.2 || isDupInTree dupTree p.2.id) = true
      . simp only [hSkip, ↓reduceIte, List.map_cons]
        exact List.Sublist.cons p.2.id ih
      . simp only [hSkip, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact List.Sublist.cons_cons p.2.id ih
  have hIdsEq : ((records.map FormatNormalize.normalizeRecord).map fun r =>
      (makeChicagoSortKey r, r)).map (fun p => p.2.id) = records.map Chicago18Record.id := by
    simp only [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hAllNd : (((records.map FormatNormalize.normalizeRecord).map fun r =>
      (makeChicagoSortKey r, r)).map fun p => p.2.id).Nodup := by
    rw [hIdsEq]; exact hNodup
  exact (hSub _).nodup hAllNd

theorem chicago_ad_singleton_no_suffix (records : List Chicago18Record)
    (hNodup : (records.map Chicago18Record.id).Nodup)
    (r : Chicago18Record) (hr : r ∈ records)
    (hIncl : includeInBibliography (FormatNormalize.normalizeRecord r) = true)
    (hNotDup : isDupInTree (buildDuplicateIds (records.map FormatNormalize.normalizeRecord)) r.id = false)
    (hSingle :
      let normRecs := records.map FormatNormalize.normalizeRecord
      let dupTree := buildDuplicateIds normRecs
      let items := buildAdSuffixItems dupTree (normRecs.map fun x => (makeChicagoSortKey x, x))
      let sorted := mergeSort cmpChicagoSuffixItem items
      (sorted.filter (fun x => x.collKey == adCollisionKey (FormatNormalize.normalizeRecord r))).length ≤ 1) :
    (buildChicagoDocIndex .authorDate records).suffixFor r.id = none := by
  let normRecs := records.map FormatNormalize.normalizeRecord
  let dupTree := buildDuplicateIds normRecs
  let keyedAll := normRecs.map fun x => (makeChicagoSortKey x, x)
  let items := buildAdSuffixItems dupTree keyedAll
  let sorted := mergeSort cmpChicagoSuffixItem items
  let nr := FormatNormalize.normalizeRecord r
  let item : ChicagoSuffixItem :=
    { collKey := adCollisionKey nr, sortKey := makeChicagoSortKey nr, recordId := r.id }
  have hItemMem : item ∈ items := by
    unfold items buildAdSuffixItems
    rw [List.mem_filterMap]
    refine ⟨(makeChicagoSortKey nr, nr),
      List.mem_map.mpr ⟨nr, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    have hIdEq : nr.id = r.id := rfl
    have hCond : (!includeInBibliography nr || isDupInTree dupTree nr.id) = false := by
      simp [nr, hIncl, hIdEq, dupTree, normRecs, hNotDup]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rfl
  have hSortedMem : item ∈ sorted := (mem_mergeSort cmpChicagoSuffixItem item items).mpr hItemMem
  have hSortedNd : (sorted.map ChicagoSuffixItem.recordId).Nodup :=
    ((mergeSort_perm cmpChicagoSuffixItem items).map ChicagoSuffixItem.recordId).nodup_iff.mpr
      (buildAdSuffixItems_ids_nodup dupTree records hNodup)
  have hRes := suffixMap_singleton_none cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_trans
    ChicagoSuffixItem.collKey ChicagoSuffixItem.recordId sorted
    (sortedItems_collKey_sorted items) hSortedNd item hSortedMem hSingle
  exact hRes

theorem chicago_ad_colliding_distinct_suffixes (records : List Chicago18Record)
    (hNodup : (records.map Chicago18Record.id).Nodup)
    (r1 r2 : Chicago18Record) (hr1 : r1 ∈ records) (hr2 : r2 ∈ records)
    (hNeId : r1.id ≠ r2.id)
    (hIncl1 : includeInBibliography (FormatNormalize.normalizeRecord r1) = true)
    (hIncl2 : includeInBibliography (FormatNormalize.normalizeRecord r2) = true)
    (hNotDup1 : isDupInTree (buildDuplicateIds (records.map FormatNormalize.normalizeRecord)) r1.id = false)
    (hNotDup2 : isDupInTree (buildDuplicateIds (records.map FormatNormalize.normalizeRecord)) r2.id = false)
    (hSameKey : adCollisionKey (FormatNormalize.normalizeRecord r1) =
                adCollisionKey (FormatNormalize.normalizeRecord r2))
    (hSmall :
      let normRecs := records.map FormatNormalize.normalizeRecord
      let dupTree := buildDuplicateIds normRecs
      let items := buildAdSuffixItems dupTree (normRecs.map fun x => (makeChicagoSortKey x, x))
      let sorted := mergeSort cmpChicagoSuffixItem items
      (sorted.filter (fun x => x.collKey == adCollisionKey (FormatNormalize.normalizeRecord r1))).length ≤ 26) :
    let idx := buildChicagoDocIndex .authorDate records
    (idx.suffixFor r1.id).isSome = true ∧
    (idx.suffixFor r2.id).isSome = true ∧
    idx.suffixFor r1.id ≠ idx.suffixFor r2.id := by
  let normRecs := records.map FormatNormalize.normalizeRecord
  let dupTree := buildDuplicateIds normRecs
  let keyedAll := normRecs.map fun x => (makeChicagoSortKey x, x)
  let items := buildAdSuffixItems dupTree keyedAll
  let sorted := mergeSort cmpChicagoSuffixItem items
  let nr1 := FormatNormalize.normalizeRecord r1
  let nr2 := FormatNormalize.normalizeRecord r2
  let item1 : ChicagoSuffixItem :=
    { collKey := adCollisionKey nr1, sortKey := makeChicagoSortKey nr1, recordId := r1.id }
  let item2 : ChicagoSuffixItem :=
    { collKey := adCollisionKey nr2, sortKey := makeChicagoSortKey nr2, recordId := r2.id }
  have hMem1 : item1 ∈ items := by
    unfold items buildAdSuffixItems
    rw [List.mem_filterMap]
    refine ⟨(makeChicagoSortKey nr1, nr1),
      List.mem_map.mpr ⟨nr1, List.mem_map.mpr ⟨r1, hr1, rfl⟩, rfl⟩, ?_⟩
    have hIdEq : nr1.id = r1.id := rfl
    have hCond : (!includeInBibliography nr1 || isDupInTree dupTree nr1.id) = false := by
      simp [nr1, hIncl1, hIdEq, dupTree, normRecs, hNotDup1]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rfl
  have hMem2 : item2 ∈ items := by
    unfold items buildAdSuffixItems
    rw [List.mem_filterMap]
    refine ⟨(makeChicagoSortKey nr2, nr2),
      List.mem_map.mpr ⟨nr2, List.mem_map.mpr ⟨r2, hr2, rfl⟩, rfl⟩, ?_⟩
    have hIdEq : nr2.id = r2.id := rfl
    have hCond : (!includeInBibliography nr2 || isDupInTree dupTree nr2.id) = false := by
      simp [nr2, hIncl2, hIdEq, dupTree, normRecs, hNotDup2]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rfl
  have hSortedNd : (sorted.map ChicagoSuffixItem.recordId).Nodup :=
    ((mergeSort_perm cmpChicagoSuffixItem items).map ChicagoSuffixItem.recordId).nodup_iff.mpr
      (buildAdSuffixItems_ids_nodup dupTree records hNodup)
  have hRes := suffixMap_group_unique cmpCharListPair cmpCharListPair_eq_iff cmpCharListPair_trans
    ChicagoSuffixItem.collKey ChicagoSuffixItem.recordId sorted
    (sortedItems_collKey_sorted items) hSortedNd item1 item2
    ((mem_mergeSort cmpChicagoSuffixItem item1 items).mpr hMem1)
    ((mem_mergeSort cmpChicagoSuffixItem item2 items).mpr hMem2)
    hSameKey hNeId hSmall
  exact hRes

theorem chicago_nb_never_overflows (records : List Chicago18Record) :
    (buildChicagoDocIndex .notesBib records).overflowGroupIds = [] := rfl

end CampCite.Chicago18.Proofs
