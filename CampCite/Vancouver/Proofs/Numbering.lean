import CampCite.Core.OrderProofs
import CampCite.Vancouver.Plan
import CampCite.Vancouver.Proofs.NumberingHelpers

namespace CampCite.Vancouver.Proofs

open CampCite.Core
open CampCite.Vancouver
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.InText

theorem parse_code_roundtrip (s : VancouverSection)
    (h : s.isUnsupported = false) : VancouverSection.parse s.code = some s := by
  cases s <;> simp_all [VancouverSection.isUnsupported, VancouverSection.code, VancouverSection.parse]

theorem assignNumbersFrom_length (k : Nat) (rs : List VancouverRecord) :
    (assignNumbersFrom k rs).length = rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons _ rest ih => simp [assignNumbersFrom, ih]

theorem assignNumbersFrom_fst_map (k : Nat) (rs : List VancouverRecord) :
    (assignNumbersFrom k rs).map Prod.fst = List.range' k rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons _ rest ih =>
    simp only [assignNumbersFrom, List.map_cons, List.length_cons, List.range'_succ]
    exact congrArg (fun xs => k :: xs) (ih (k + 1))

theorem assignNumbersFrom_snd_map (k : Nat) (rs : List VancouverRecord) :
    (assignNumbersFrom k rs).map Prod.snd = rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rest ih =>
    simp only [assignNumbersFrom, List.map_cons]
    exact congrArg (fun xs => r :: xs) (ih (k + 1))

theorem assignNumbersFrom_mem_bounds (k : Nat) (rs : List VancouverRecord)
    {n : Nat} {r : VancouverRecord} (h : (n, r) ∈ assignNumbersFrom k rs) :
    k ≤ n ∧ n < k + rs.length := by
  induction rs generalizing k with
  | nil => simp [assignNumbersFrom] at h
  | cons _ rest ih =>
    simp only [assignNumbersFrom, List.mem_cons, List.length_cons] at h ⊢
    rcases h with hEq | hRest
    . rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; omega
    . have ⟨hLo, hHi⟩ := ih (k + 1) hRest; omega

theorem assignNumbersFrom_mem_snd (k : Nat) (rs : List VancouverRecord)
    {n : Nat} {r : VancouverRecord} (h : (n, r) ∈ assignNumbersFrom k rs) : r ∈ rs := by
  have hMap : r ∈ (assignNumbersFrom k rs).map Prod.snd := List.mem_map.mpr ⟨(n, r), h, rfl⟩
  rwa [assignNumbersFrom_snd_map] at hMap

theorem orderedBibliography_contiguous (doc : VancouverDocument) :
    (buildVancouverDocIndex doc).orderedBibliography.map Prod.fst =
      List.range' 1 (buildVancouverDocIndex doc).orderedBibliography.length := by
  unfold buildVancouverDocIndex; dsimp only
  rw [assignNumbersFrom_fst_map, assignNumbersFrom_length]

theorem orderedBibliography_pos (doc : VancouverDocument)
    {k : Nat} {r : VancouverRecord} (h : (k, r) ∈ (buildVancouverDocIndex doc).orderedBibliography) :
    1 ≤ k ∧ k ≤ (buildVancouverDocIndex doc).orderedBibliography.length := by
  unfold buildVancouverDocIndex at h ⊢; dsimp only at h ⊢
  have ⟨hLo, hHi⟩ := assignNumbersFrom_mem_bounds 1 _ h
  rw [assignNumbersFrom_length]; omega

theorem orderedBibliography_mem_and_numberable (doc : VancouverDocument)
    {k : Nat} {r : VancouverRecord}
    (h : (k, r) ∈ (buildVancouverDocIndex doc).orderedBibliography) :
    r ∈ doc.records ∧ isNumberableRecord r = true := by
  unfold buildVancouverDocIndex at h; dsimp only at h
  have hMem := assignNumbersFrom_mem_snd 1 _ h
  rcases List.mem_append.mp hMem with hCited | hUncited
  . rcases List.mem_filterMap.mp hCited with ⟨cid, _, hL⟩
    cases hFind : bstFind (fun k (x : VancouverRecord) => cmpCharList k.chars x.id.chars) cid
        (bstOfSorted (splitUniqueAndDup
          (mergeSort (fun (a b : VancouverRecord) => cmpCharList a.id.chars b.id.chars) doc.records)).1) with
    | none => simp [hFind] at hL
    | some r0 =>
      simp only [hFind] at hL
      by_cases hNum : isNumberableRecord r0 = true
      . simp only [hNum, ↓reduceIte, Option.some.injEq] at hL
        subst hL
        have hInUniq := (bstFind_ofSorted_sound _ _ cid r0 hFind).1
        have hInSorted := splitUniqueAndDup_mem_left _ hInUniq
        exact ⟨(mem_mergeSort _ _ _).mp hInSorted, hNum⟩
      . simp [hNum] at hL
  . have ⟨hrIn, hFilt⟩ := List.mem_filter.mp hUncited
    simp only [Bool.and_eq_true] at hFilt
    exact ⟨hrIn, hFilt.2⟩

theorem orderedBibliography_no_personalComm (doc : VancouverDocument)
    {k : Nat} {r : VancouverRecord}
    (h : (k, r) ∈ (buildVancouverDocIndex doc).orderedBibliography) :
    r.vancouverSection.isPersonalComm = false := by
  have hNum := (orderedBibliography_mem_and_numberable doc h).2
  simpa [isNumberableRecord] using hNum

private def docSortedNumPairs (doc : VancouverDocument) : List (RecordId × Nat) :=
  mergeSort (fun (a b : RecordId × Nat) => cmpCharList a.1.chars b.1.chars)
    ((buildVancouverDocIndex doc).orderedBibliography.map (fun (n, rec) => (rec.id, n)))

private theorem lookupNumber_eq_find (doc : VancouverDocument) (rid : RecordId) :
    (buildVancouverDocIndex doc).lookupNumber rid =
      (bstFind (fun k (p : RecordId × Nat) => cmpCharList k p.1.chars) rid.chars
        (bstOfSorted (docSortedNumPairs doc))).map Prod.snd := by
  change (bstFind (fun key (p : RecordId × Nat) => cmpCharList key.chars p.1.chars) rid
    (bstOfSorted (docSortedNumPairs doc))).map Prod.snd = _
  rw [bstFind_map_key CleanText.chars (fun k (p : RecordId × Nat) => cmpCharList k p.1.chars) rid]

theorem lookupNumber_none_of_not_ordered (doc : VancouverDocument) (rid : RecordId)
    (hMiss : ∀ p ∈ (buildVancouverDocIndex doc).orderedBibliography, p.2.id ≠ rid) :
    (buildVancouverDocIndex doc).lookupNumber rid = none := by
  rw [lookupNumber_eq_find]
  have hNone := bstFind_ofSorted_key_none cmpCharList (fun p : RecordId × Nat => p.1.chars)
    cmpCharList_eq_iff (docSortedNumPairs doc) rid.chars fun v hv hEq => by
      rcases List.mem_map.mp ((mem_mergeSort _ _ _).mp hv) with ⟨⟨k, r⟩, hr, hmk⟩
      have hv1 : v.1 = r.id := (congrArg Prod.fst hmk).symm
      exact hMiss (k, r) hr (hv1 ▸ cleanText_eq_of_chars hEq)
  rw [hNone]; rfl

theorem lookupNumber_none_of_personalComm (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup)
    {r : VancouverRecord} (hr : r ∈ doc.records)
    (hPc : r.vancouverSection = .ch13_personal_comm) :
    (buildVancouverDocIndex doc).lookupNumber r.id = none := by
  apply lookupNumber_none_of_not_ordered
  intro ⟨k, r'⟩ hMem hIdEq
  have ⟨hr'In, hNum⟩ := orderedBibliography_mem_and_numberable doc hMem
  have hEq := nodup_eq_of_map_eq VancouverRecord.id doc.records hNd hr'In hr hIdEq
  subst hEq
  simp [isNumberableRecord, VancouverSection.isPersonalComm, hPc] at hNum

theorem orderedBibliography_nodup_ids (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup) :
    ((buildVancouverDocIndex doc).orderedBibliography.map (fun p => p.2.id)).Nodup := by
  unfold buildVancouverDocIndex; dsimp only
  let sortedRecs := mergeSort (fun (a b : VancouverRecord) => cmpCharList a.id.chars b.id.chars) doc.records
  have hSortedNd : (sortedRecs.map VancouverRecord.id).Nodup :=
    ((mergeSort_perm _ doc.records).map VancouverRecord.id).nodup_iff.mpr hNd
  rw [splitUniqueAndDup_of_nodup sortedRecs hSortedNd]; dsimp only
  have hReassoc : ∀ xs : List (Nat × VancouverRecord),
      xs.map (fun p => p.2.id) = (xs.map Prod.snd).map VancouverRecord.id := fun _ => by rw [List.map_map]; rfl
  rw [hReassoc, assignNumbersFrom_snd_map, List.map_append, List.nodup_append]
  let lookupRec (rid : RecordId) : Option VancouverRecord :=
    bstFind (fun k (r : VancouverRecord) => cmpCharList k.chars r.id.chars) rid (bstOfSorted sortedRecs)
  let lookupNumberable (rid : RecordId) : Option VancouverRecord :=
    match lookupRec rid with
    | some r => if isNumberableRecord r then some r else none
    | none => none
  let rawOccs := collectClusterOccs lookupNumberable doc.clusters
  let occsById := mergeSort cmpOcc rawOccs
  let firstOccs := Core.dedupFirstByKey Prod.fst occsById
  let citedOrder := mergeSort (fun (a b : RecordId × Nat) => cmpNat a.2 b.2) firstOccs
  let citedIds := citedOrder.map Prod.fst
  let citedIdSorted := mergeSort (fun (a b : RecordId) => cmpCharList a.chars b.chars) citedIds
  have hCitedIdsNd : citedIds.Nodup :=
    ((mergeSort_perm _ firstOccs).map Prod.fst).nodup_iff.mpr
      (dedupFirstByKey_nodup occsById (mergeSort_sorted cmpOcc cmpOcc_asymm rawOccs))
  have hLookupId : ∀ rid r, lookupNumberable rid = some r → r.id = rid := by
    intro rid r hL
    cases hFind : lookupRec rid with
    | none => simp [lookupNumberable, hFind] at hL
    | some r0 =>
      simp only [lookupNumberable, hFind] at hL
      by_cases hNum : isNumberableRecord r0 = true
      . simp only [hNum, ↓reduceIte, Option.some.injEq] at hL
        subst hL
        exact (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp
          (bstFind_ofSorted_sound _ sortedRecs rid r0 hFind).2)).symm
      . simp [hNum] at hL
  refine ⟨filterMap_lookup_nodup lookupNumberable hLookupId citedIds hCitedIdsNd,
          (List.filter_sublist.map VancouverRecord.id).nodup hNd, ?_⟩
  intro id1 h1 id2 h2 hEq; subst hEq
  rcases List.mem_map.mp h1 with ⟨r1, hr1, rfl⟩
  rcases List.mem_map.mp h2 with ⟨r2, hr2, hr2Id⟩
  rcases List.mem_filterMap.mp hr1 with ⟨cid, hcid, hcidL⟩
  have hCidEq := hLookupId cid r1 hcidL
  have hF := (List.mem_filter.mp hr2).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF
  have hFound := bstFind_ofSorted_key_some cmpCharList (fun d : RecordId => d.chars)
    cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans citedIdSorted
    (mergeSort_sorted (fun (a b : RecordId) => cmpCharList a.chars b.chars)
      (fun a b => cmpCharList_asymm a.chars b.chars) citedIds)
    cid ((mem_mergeSort (fun (a b : RecordId) => cmpCharList a.chars b.chars) cid citedIds).mpr hcid)
    (fun _ _ hch => cleanText_eq_of_chars hch)
  have hNotCited : (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars)
      cid (bstOfSorted citedIdSorted)).isSome = false := by rw [← hCidEq, ← hr2Id]; exact hF.1.2
  rw [bstFind_map_key CleanText.chars (fun k (d : RecordId) => cmpCharList k d.chars) cid, hFound] at hNotCited
  cases hNotCited

theorem orderedBibliography_injective_num (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup)
    {k1 k2 : Nat} {r1 r2 : VancouverRecord}
    (h1 : (k1, r1) ∈ (buildVancouverDocIndex doc).orderedBibliography)
    (h2 : (k2, r2) ∈ (buildVancouverDocIndex doc).orderedBibliography) :
    k1 = k2 ↔ r1.id = r2.id := by
  have hFstNd : ((buildVancouverDocIndex doc).orderedBibliography.map Prod.fst).Nodup := by
    rw [orderedBibliography_contiguous]; exact List.nodup_range'
  have hIdNd := orderedBibliography_nodup_ids doc hNd
  exact ⟨fun hk => congrArg (fun p => p.2.id) (nodup_eq_of_map_eq Prod.fst _ hFstNd h1 h2 hk),
         fun hid => congrArg Prod.fst (nodup_eq_of_map_eq (fun p : Nat × VancouverRecord => p.2.id) _ hIdNd h1 h2 hid)⟩

theorem lookupNumber_of_mem_ordered (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup)
    {k : Nat} {r : VancouverRecord}
    (h : (k, r) ∈ (buildVancouverDocIndex doc).orderedBibliography) :
    (buildVancouverDocIndex doc).lookupNumber r.id = some k := by
  let numPairs := (buildVancouverDocIndex doc).orderedBibliography.map (fun (n, rec) => (rec.id, n))
  have hPairsNd : (numPairs.map Prod.fst).Nodup := by
    have hEq : numPairs.map Prod.fst = (buildVancouverDocIndex doc).orderedBibliography.map (fun p => p.2.id) := by
      rw [List.map_map]; rfl
    rw [hEq]; exact orderedBibliography_nodup_ids doc hNd
  have hSortedNd : ((docSortedNumPairs doc).map Prod.fst).Nodup :=
    ((mergeSort_perm _ numPairs).map Prod.fst).nodup_iff.mpr hPairsNd
  have hInSorted : (r.id, k) ∈ docSortedNumPairs doc := (mem_mergeSort _ _ _).mpr (List.mem_map.mpr ⟨(k, r), h, rfl⟩)
  have hFind := bstFind_ofSorted_key_some cmpCharList (fun p : RecordId × Nat => p.1.chars)
    cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans (docSortedNumPairs doc)
    (mergeSort_sorted _ (fun a b => cmpCharList_asymm a.1.chars b.1.chars) numPairs)
    (r.id, k) hInSorted
    (fun w hw hch => nodup_eq_of_map_eq Prod.fst _ hSortedNd hw hInSorted (cleanText_eq_of_chars hch))
  rw [lookupNumber_eq_find, hFind]; rfl

theorem lookupNumber_injective (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup)
    {rid1 rid2 : RecordId} {k : Nat}
    (h1 : (buildVancouverDocIndex doc).lookupNumber rid1 = some k)
    (h2 : (buildVancouverDocIndex doc).lookupNumber rid2 = some k) :
    rid1 = rid2 := by
  rw [lookupNumber_eq_find, Option.map_eq_some_iff] at h1 h2
  rcases h1 with ⟨⟨id1, n1⟩, hFind1, rfl⟩
  rcases h2 with ⟨⟨id2, n2⟩, hFind2, hEqN⟩
  have ⟨hm1, heq1⟩ := bstFind_ofSorted_sound _ (docSortedNumPairs doc) rid1.chars (id1, n1) hFind1
  have ⟨hm2, heq2⟩ := bstFind_ofSorted_sound _ (docSortedNumPairs doc) rid2.chars (id2, n2) hFind2
  rcases List.mem_map.mp ((mem_mergeSort _ _ _).mp hm1) with ⟨⟨k1, r1⟩, hr1, hmk1⟩
  rcases List.mem_map.mp ((mem_mergeSort _ _ _).mp hm2) with ⟨⟨k2, r2⟩, hr2, hmk2⟩
  rcases Prod.mk.inj hmk1 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hmk2 with ⟨rfl, rfl⟩
  rw [cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp heq1),
      cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp heq2),
      (orderedBibliography_injective_num doc hNd hr1 hr2).mp hEqN.symm]

def isValidNumbering (doc : VancouverDocument) : Prop :=
  let idx := buildVancouverDocIndex doc
  idx.orderedBibliography.map Prod.fst = List.range' 1 idx.orderedBibliography.length ∧
  (∀ p ∈ idx.orderedBibliography, p.2.vancouverSection.isPersonalComm = false) ∧
  (∀ rid1 rid2 k, idx.lookupNumber rid1 = some k → idx.lookupNumber rid2 = some k → rid1 = rid2)

theorem buildVancouverDocIndex_isValidNumbering (doc : VancouverDocument)
    (hNd : (doc.records.map VancouverRecord.id).Nodup) :
    isValidNumbering doc :=
  ⟨orderedBibliography_contiguous doc,
   fun ⟨_, _⟩ hp => orderedBibliography_no_personalComm doc hp,
   fun _ _ _ h1 h2 => lookupNumber_injective doc hNd h1 h2⟩

theorem prepareClusterItems_sorted (idx : VancouverDocIndex) (items : List CitationItem) :
    isSortedBy (fun a b => cmpOptNat a.numOpt b.numOpt) (prepareClusterItems idx items) = true := by
  unfold prepareClusterItems; dsimp only
  apply isSortedBy_of_lex_fst
  exact mergeSort_sorted _ (fun a b => lexOrd_cmp_asymm cmpOptNat Core.cmpOptNat_eq_iff Core.cmpOptNat_asymm (cmpNat_asymm a.origIdx b.origIdx)) _

theorem collapseNumberRuns_three_consecutive (e1 e2 e3 : IndexedItem) (n : Nat)
    (h1 : bareNumber? e1 = some n)
    (h2 : bareNumber? e2 = some (n + 1))
    (h3 : bareNumber? e3 = some (n + 2)) :
    collapseNumberRuns [e1, e2, e3] =
      [concatCleanLinear [CleanText.ofNat n, ct "-", CleanText.ofNat (n + 2)]] := by
  simp [collapseNumberRuns, collapseRunsGo, emitRun, h1, h2, h3]

theorem collapseNumberRuns_two_consecutive (e1 e2 : IndexedItem) (n : Nat)
    (h1 : bareNumber? e1 = some n)
    (h2 : bareNumber? e2 = some (n + 1)) :
    collapseNumberRuns [e1, e2] = [CleanText.ofNat n, CleanText.ofNat (n + 1)] := by
  simp [collapseNumberRuns, collapseRunsGo, emitRun, h1, h2]

theorem collapseNumberRuns_decorated_no_collapse (e : IndexedItem) (rest : List IndexedItem)
    (hDec : bareNumber? e = none) :
    collapseNumberRuns (e :: rest) = formatSingleNumberedText e :: collapseNumberRuns rest := by
  simp [collapseNumberRuns, collapseRunsGo, hDec]

end CampCite.Vancouver.Proofs
