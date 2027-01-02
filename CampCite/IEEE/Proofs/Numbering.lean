import CampCite.IEEE.Plan

namespace CampCite.IEEE.Proofs

open CampCite.Core
open CampCite.IEEE
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatCommon
open CampCite.IEEE.InText

theorem assignNumbersFrom_length (k : Nat) (rs : List IEEERecord) :
    (assignNumbersFrom k rs).length = rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons _ rest ih => simp [assignNumbersFrom, ih]

theorem assignNumbersFrom_fst_map (k : Nat) (rs : List IEEERecord) :
    (assignNumbersFrom k rs).map Prod.fst = List.range' k rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons _ rest ih =>
    simp only [assignNumbersFrom, List.map_cons, List.length_cons, List.range'_succ]
    exact congrArg (fun xs => k :: xs) (ih (k + 1))

theorem assignNumbersFrom_snd_map (k : Nat) (rs : List IEEERecord) :
    (assignNumbersFrom k rs).map Prod.snd = rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rest ih =>
    simp only [assignNumbersFrom, List.map_cons]
    exact congrArg (fun xs => r :: xs) (ih (k + 1))

theorem assignNumbersFrom_mem_bounds (k : Nat) (rs : List IEEERecord)
    {n : Nat} {r : IEEERecord} (h : (n, r) ∈ assignNumbersFrom k rs) :
    k ≤ n ∧ n < k + rs.length := by
  induction rs generalizing k with
  | nil => simp [assignNumbersFrom] at h
  | cons r0 rest ih =>
    simp only [assignNumbersFrom, List.mem_cons, List.length_cons] at h ⊢
    rcases h with hEq | hRest
    . rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; omega
    . have ⟨hLo, hHi⟩ := ih (k + 1) hRest; omega

theorem orderedBibliography_contiguous (doc : IEEEDocument) :
    (buildIEEEDocIndex doc).orderedBibliography.map Prod.fst =
      List.range' 1 (buildIEEEDocIndex doc).orderedBibliography.length := by
  unfold buildIEEEDocIndex; dsimp only
  rw [assignNumbersFrom_fst_map, assignNumbersFrom_length]

theorem orderedBibliography_pos (doc : IEEEDocument)
    {k : Nat} {r : IEEERecord} (h : (k, r) ∈ (buildIEEEDocIndex doc).orderedBibliography) :
    1 ≤ k ∧ k ≤ (buildIEEEDocIndex doc).orderedBibliography.length := by
  unfold buildIEEEDocIndex at h ⊢; dsimp only at h ⊢
  have ⟨hLo, hHi⟩ := assignNumbersFrom_mem_bounds 1 _ h
  rw [assignNumbersFrom_length]; omega

private theorem bstFind_map_key {α κ₁ κ₂ : Type} (f : κ₁ → κ₂) (c : κ₂ → α → Ordering)
    (k : κ₁) : ∀ t : BST α,
      bstFind (fun x a => c (f x) a) k t = bstFind c (f k) t
  | .leaf => rfl
  | .node l v r => by
    unfold bstFind
    cases c (f k) v with
    | eq => rfl
    | lt => exact bstFind_map_key f c k l
    | gt => exact bstFind_map_key f c k r

private theorem splitUniqueAndDupAux_of_nodup :
    ∀ (rest : List IEEERecord) (cur : IEEERecord) (revUniq : List IEEERecord) (revDup : List RecordId),
      cur.id ∉ rest.map IEEERecord.id →
      (rest.map IEEERecord.id).Nodup →
      splitUniqueAndDupAux cur false revUniq revDup rest =
        (revUniq.reverse ++ cur :: rest, revDup.reverse)
  | [], cur, revUniq, revDup, _, _ => by simp [splitUniqueAndDupAux]
  | r :: rest, cur, revUniq, revDup, hNotMem, hNd => by
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    simp only [List.map_cons, List.nodup_cons] at hNd
    unfold splitUniqueAndDupAux
    have hNe : (r.id == cur.id) = false := beq_false_of_ne (Ne.symm hNotMem.1)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [splitUniqueAndDupAux_of_nodup rest r (cur :: revUniq) revDup hNd.1 hNd.2]
    simp [List.reverse_cons, List.append_assoc]

theorem splitUniqueAndDup_of_nodup (rs : List IEEERecord)
    (hNd : (rs.map IEEERecord.id).Nodup) :
    splitUniqueAndDup rs = (rs, []) := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    simpa [splitUniqueAndDup] using splitUniqueAndDupAux_of_nodup rest r [] [] hNd.1 hNd.2

private def cmpOcc (a b : RecordId × Nat) : Ordering :=
  Core.lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2)

private theorem cmpOcc_asymm (a b : RecordId × Nat) :
    cmpOcc a b = .lt ↔ cmpOcc b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm (cmpNat_asymm a.2 b.2)

private theorem cmpOptNat_asymm (a b : Option Nat) : cmpOptNat a b = .lt ↔ cmpOptNat b a = .gt := by
  cases a <;> cases b <;> simp [cmpOptNat, cmpNat_asymm]

private theorem cmpOptNat_eq_iff (a b : Option Nat) : cmpOptNat a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpOptNat, cmpNat_eq_iff]

private theorem isSortedBy_mem_le {α : Type} (cmp : α → α → Ordering)
    (hTransLe : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt) :
    ∀ {x : α} {xs : List α}, isSortedBy cmp (x :: xs) = true → ∀ y ∈ xs, cmp x y ≠ .gt
  | _, [], _, _, hy => by simp at hy
  | x, y :: rest, hS, z, hz => by
    simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hS
    rcases List.mem_cons.mp hz with rfl | hz'
    . exact hS.1
    . exact hTransLe x y z hS.1 (isSortedBy_mem_le cmp hTransLe hS.2 z hz')

private theorem isSortedBy_tail {α : Type} (cmp : α → α → Ordering) (x : α) (xs : List α)
    (hS : isSortedBy cmp (x :: xs) = true) : isSortedBy cmp xs = true := by
  cases xs with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hS).2

private theorem mem_dedupGo {α κ : Type} [BEq κ] (keyOf : α → κ) :
    ∀ (prev : κ) (xs : List α) {z : α}, z ∈ dedupFirstByKeyGo keyOf prev xs → z ∈ xs
  | _, [], _, hz => by simp [dedupFirstByKeyGo] at hz
  | prev, y :: ys, z, hz => by
    unfold dedupFirstByKeyGo at hz; dsimp only at hz
    split at hz
    . exact List.mem_cons_of_mem y (mem_dedupGo keyOf prev ys hz)
    . rcases List.mem_cons.mp hz with rfl | hz'
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem y (mem_dedupGo keyOf (keyOf y) ys hz')

private theorem rid_ne_of_sandwich {a b c : RecordId} (hNe : b ≠ a)
    (hAB : cmpCharList a.chars b.chars ≠ .gt) (hBC : cmpCharList b.chars c.chars ≠ .gt) : c ≠ a := by
  intro hEq; rw [hEq] at hBC
  cases hC : cmpCharList a.chars b.chars with
  | eq => exact hNe (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp hC)).symm
  | gt => exact hAB hC
  | lt => exact hBC ((cmpCharList_asymm _ _).mp hC)

private theorem cmpOcc_le_trans (a b c : RecordId × Nat)
    (h1 : cmpOcc a b ≠ .gt) (h2 : cmpOcc b c ≠ .gt) : cmpOcc a c ≠ .gt := by
  apply le_trans_of_strict cmpOcc _ _ h1 h2
  . intro ⟨rx, nx⟩ ⟨ry, ny⟩
    simp only [cmpOcc, lexOrd_eq_iff, cmpCharList_eq_iff, cmpNat_eq_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨cleanText_eq_of_chars h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨congrArg CleanText.chars h1, h2⟩⟩
  . intro x y z
    exact lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans (cmpNat_trans x.2 y.2 z.2)

private theorem cmpOcc_head_min {r0 : RecordId} {p0 : Nat} {rest : List (RecordId × Nat)}
    (hR0Le : ∀ z ∈ rest, cmpOcc (r0, p0) z ≠ .gt) {p' : Nat}
    (hp' : (r0, p') ∈ (r0, p0) :: rest) : p0 ≤ p' := by
  rcases List.mem_cons.mp hp' with hH | hT
  . rcases Prod.mk.inj hH with ⟨_, rfl⟩; exact Nat.le_refl _
  . have hOrd := hR0Le (r0, p') hT
    unfold cmpOcc Core.lexOrd at hOrd
    rw [(cmpCharList_eq_iff r0.chars r0.chars).mpr rfl] at hOrd
    exact Nat.le_of_not_lt fun hLt => hOrd ((cmpNat_gt_iff p0 p').mpr hLt)

private theorem cmpOcc_key_le {r0 : RecordId} {p0 : Nat} {rest : List (RecordId × Nat)}
    (hR0Le : ∀ z ∈ rest, cmpOcc (r0, p0) z ≠ .gt) :
    ∀ z ∈ rest, cmpCharList r0.chars z.1.chars ≠ .gt := fun z hz hGt => by
  have hOrd := hR0Le z hz; unfold cmpOcc Core.lexOrd at hOrd; rw [hGt] at hOrd; exact hOrd rfl

private theorem dedupGo_spec :
    ∀ (prev : RecordId) (xs : List (RecordId × Nat)),
      isSortedBy cmpOcc xs = true →
      (∀ z ∈ xs, cmpCharList prev.chars z.1.chars ≠ .gt) →
      prev ∉ (dedupFirstByKeyGo Prod.fst prev xs).map Prod.fst ∧
      ((dedupFirstByKeyGo Prod.fst prev xs).map Prod.fst).Nodup ∧
      ∀ {rid : RecordId} {p : Nat},
        (rid, p) ∈ dedupFirstByKeyGo Prod.fst prev xs → ∀ p', (rid, p') ∈ xs → p ≤ p'
  | _, [], _, _ => by simp [dedupFirstByKeyGo]
  | prev, (r0, p0) :: rest, hS, hLe => by
    have hS_rest := isSortedBy_tail cmpOcc (r0, p0) rest hS
    have hR0Le := isSortedBy_mem_le cmpOcc cmpOcc_le_trans hS
    unfold dedupFirstByKeyGo; dsimp only
    by_cases hEq : (r0 == prev) = true
    . simp only [hEq, ↓reduceIte]
      have ⟨hNotP, hNd, hMin⟩ := dedupGo_spec prev rest hS_rest (fun z hz => hLe z (List.mem_cons_of_mem _ hz))
      refine ⟨hNotP, hNd, fun {rid p} hMem p' hp' => ?_⟩
      rcases List.mem_cons.mp hp' with hH | hT
      . rcases Prod.mk.inj hH with ⟨rfl, _⟩
        have hIn : rid ∈ (dedupFirstByKeyGo Prod.fst prev rest).map Prod.fst :=
          List.mem_map.mpr ⟨(rid, p), hMem, rfl⟩
        exact False.elim (hNotP (beq_iff_eq.mp hEq ▸ hIn))
      . exact hMin hMem p' hT
    . simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or, List.nodup_cons]
      have hR0NeP : r0 ≠ prev := fun h => hEq (beq_iff_eq.mpr h)
      have hR0Key := cmpOcc_key_le hR0Le
      have ⟨hNotR0, hNdR0, hMinR0⟩ := dedupGo_spec r0 rest hS_rest hR0Key
      have hNotPrevTail : prev ∉ (dedupFirstByKeyGo Prod.fst r0 rest).map Prod.fst := fun hIn => by
        rcases List.mem_map.mp hIn with ⟨z, hzMem, hzKey⟩
        exact rid_ne_of_sandwich hR0NeP (hLe (r0, p0) List.mem_cons_self)
          (hR0Key z (mem_dedupGo Prod.fst r0 rest hzMem)) hzKey
      refine ⟨⟨Ne.symm hR0NeP, hNotPrevTail⟩, ⟨hNotR0, hNdR0⟩, fun {rid p} hMem p' hp' => ?_⟩
      rcases hMem with hHead | hTail
      . rcases Prod.mk.inj hHead with ⟨rfl, rfl⟩; exact cmpOcc_head_min hR0Le (List.mem_cons.mpr hp')
      . rcases hp' with hH | hT
        . rcases Prod.mk.inj hH with ⟨rfl, _⟩
          exact False.elim (hNotR0 (List.mem_map.mpr ⟨(rid, p), hTail, rfl⟩))
        . exact hMinR0 hTail p' hT

private theorem dedupFirstByKey_spec (xs : List (RecordId × Nat)) (hS : isSortedBy cmpOcc xs = true) :
    ((Core.dedupFirstByKey Prod.fst xs).map Prod.fst).Nodup ∧
    ∀ {rid : RecordId} {p : Nat},
      (rid, p) ∈ Core.dedupFirstByKey Prod.fst xs → ∀ p', (rid, p') ∈ xs → p ≤ p' := by
  cases xs with
  | nil => simp [Core.dedupFirstByKey]
  | cons hd rest =>
    rcases hd with ⟨r0, p0⟩
    have hR0Le := isSortedBy_mem_le cmpOcc cmpOcc_le_trans hS
    have ⟨hNotR0, hNdR0, hMinR0⟩ := dedupGo_spec r0 rest (isSortedBy_tail cmpOcc (r0, p0) rest hS) (cmpOcc_key_le hR0Le)
    refine ⟨by simpa [Core.dedupFirstByKey] using And.intro hNotR0 hNdR0, fun {rid p} hMem p' hp' => ?_⟩
    simp only [Core.dedupFirstByKey, List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    . rcases Prod.mk.inj hHead with ⟨rfl, rfl⟩; exact cmpOcc_head_min hR0Le hp'
    . rcases List.mem_cons.mp hp' with hH | hT
      . rcases Prod.mk.inj hH with ⟨rfl, _⟩
        exact False.elim (hNotR0 (List.mem_map.mpr ⟨(rid, p), hTail, rfl⟩))
      . exact hMinR0 hTail p' hT

theorem firstOccs_is_min_pos (rawOccs : List (RecordId × Nat))
    {rid : RecordId} {p : Nat}
    (hMem : (rid, p) ∈ Core.dedupFirstByKey Prod.fst
      (mergeSort (fun a b => Core.lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2)) rawOccs)) :
    ∀ p', (rid, p') ∈ rawOccs → p ≤ p' := fun p' hp' =>
  (dedupFirstByKey_spec (mergeSort cmpOcc rawOccs) (mergeSort_sorted cmpOcc cmpOcc_asymm rawOccs)).2
    hMem p' ((mem_mergeSort cmpOcc _ _).mpr hp')

theorem lookupRecord_of_nodup (doc : IEEEDocument)
    (hNd : (doc.records.map IEEERecord.id).Nodup)
    {r : IEEERecord} (hr : r ∈ doc.records) :
    (buildIEEEDocIndex doc).lookupRecord r.id = some r := by
  unfold buildIEEEDocIndex IEEEDocIndex.lookupRecord; dsimp only
  let sortedRecs := mergeSort (fun (a b : IEEERecord) => cmpCharList a.id.chars b.id.chars) doc.records
  have hSortedNd : (sortedRecs.map IEEERecord.id).Nodup :=
    ((mergeSort_perm _ doc.records).map IEEERecord.id).nodup_iff.mpr hNd
  rw [splitUniqueAndDup_of_nodup sortedRecs hSortedNd]; dsimp only
  have hSorted := mergeSort_sorted (fun (a b : IEEERecord) => cmpCharList a.id.chars b.id.chars)
    (fun a b => cmpCharList_asymm a.id.chars b.id.chars) doc.records
  have hrSorted : r ∈ sortedRecs := (mem_mergeSort _ _ _).mpr hr
  rw [bstFind_map_key CleanText.chars (fun k (x : IEEERecord) => cmpCharList k x.id.chars) r.id]
  exact bstFind_ofSorted_key_some cmpCharList (fun x : IEEERecord => x.id.chars)
    cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans sortedRecs hSorted r hrSorted
    (fun w hw hch => nodup_eq_of_map_eq IEEERecord.id sortedRecs hSortedNd hw hrSorted
      (cleanText_eq_of_chars hch))

private theorem filterMap_lookup_nodup (lookupRec : RecordId → Option IEEERecord)
    (hId : ∀ rid r, lookupRec rid = some r → r.id = rid) :
    ∀ (ids : List RecordId), ids.Nodup → ((ids.filterMap lookupRec).map IEEERecord.id).Nodup
  | [], _ => by simp
  | id0 :: rest, hINd => by
    simp only [List.nodup_cons] at hINd
    cases hL : lookupRec id0 with
    | none => simp [hL, filterMap_lookup_nodup lookupRec hId rest hINd.2]
    | some r0 =>
      have hId0 := hId id0 r0 hL
      simp only [List.filterMap_cons, hL, List.map_cons, List.nodup_cons]
      refine ⟨?_, filterMap_lookup_nodup lookupRec hId rest hINd.2⟩
      intro hMem
      rcases List.mem_map.mp hMem with ⟨r1, hr1, hr1Eq⟩
      rcases List.mem_filterMap.mp hr1 with ⟨id1, hid1, hid1L⟩
      rw [hId0, hId id1 r1 hid1L] at hr1Eq
      exact hINd.1 (hr1Eq ▸ hid1)

theorem orderedBibliography_nodup_ids (doc : IEEEDocument)
    (hNd : (doc.records.map IEEERecord.id).Nodup) :
    ((buildIEEEDocIndex doc).orderedBibliography.map (fun p => p.2.id)).Nodup := by
  unfold buildIEEEDocIndex; dsimp only
  let sortedRecs := mergeSort (fun (a b : IEEERecord) => cmpCharList a.id.chars b.id.chars) doc.records
  have hSortedNd : (sortedRecs.map IEEERecord.id).Nodup :=
    ((mergeSort_perm _ doc.records).map IEEERecord.id).nodup_iff.mpr hNd
  rw [splitUniqueAndDup_of_nodup sortedRecs hSortedNd]; dsimp only
  have hReassoc : ∀ xs : List (Nat × IEEERecord),
      xs.map (fun p => p.2.id) = (xs.map Prod.snd).map IEEERecord.id := fun _ => by rw [List.map_map]; rfl
  rw [hReassoc, assignNumbersFrom_snd_map, List.map_append, List.nodup_append]
  let lookupRec (rid : RecordId) : Option IEEERecord :=
    bstFind (fun k (r : IEEERecord) => cmpCharList k.chars r.id.chars) rid (bstOfSorted sortedRecs)
  let rawOccs := collectClusterOccs lookupRec doc.clusters
  let occsById := mergeSort cmpOcc rawOccs
  let firstOccs := Core.dedupFirstByKey Prod.fst occsById
  let citedOrder := mergeSort (fun (a b : RecordId × Nat) => cmpNat a.2 b.2) firstOccs
  let citedIds := citedOrder.map Prod.fst
  let citedIdSorted := mergeSort (fun (a b : RecordId) => cmpCharList a.chars b.chars) citedIds
  have hCitedIdsNd : citedIds.Nodup :=
    ((mergeSort_perm _ firstOccs).map Prod.fst).nodup_iff.mpr
      (dedupFirstByKey_spec occsById (mergeSort_sorted cmpOcc cmpOcc_asymm rawOccs)).1
  have hLookupId : ∀ rid r, lookupRec rid = some r → r.id = rid := fun rid r hFind =>
    (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp (bstFind_ofSorted_sound _ sortedRecs rid r hFind).2)).symm
  refine ⟨filterMap_lookup_nodup lookupRec hLookupId citedIds hCitedIdsNd,
          (List.filter_sublist.map IEEERecord.id).nodup hNd, ?_⟩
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
      cid (bstOfSorted citedIdSorted)).isSome = false := by rw [← hCidEq, ← hr2Id]; exact hF.2
  rw [bstFind_map_key CleanText.chars (fun k (d : RecordId) => cmpCharList k d.chars) cid, hFound] at hNotCited
  cases hNotCited

theorem orderedBibliography_injective_num (doc : IEEEDocument)
    (hNd : (doc.records.map IEEERecord.id).Nodup)
    {k1 k2 : Nat} {r1 r2 : IEEERecord}
    (h1 : (k1, r1) ∈ (buildIEEEDocIndex doc).orderedBibliography)
    (h2 : (k2, r2) ∈ (buildIEEEDocIndex doc).orderedBibliography) :
    k1 = k2 ↔ r1.id = r2.id := by
  have hFstNd : ((buildIEEEDocIndex doc).orderedBibliography.map Prod.fst).Nodup := by
    rw [orderedBibliography_contiguous]; exact List.nodup_range'
  have hIdNd := orderedBibliography_nodup_ids doc hNd
  exact ⟨fun hk => congrArg (fun p => p.2.id) (nodup_eq_of_map_eq Prod.fst _ hFstNd h1 h2 hk),
         fun hid => congrArg Prod.fst (nodup_eq_of_map_eq (fun p : Nat × IEEERecord => p.2.id) _ hIdNd h1 h2 hid)⟩

private def docSortedNumPairs (doc : IEEEDocument) : List (RecordId × Nat) :=
  mergeSort (fun (a b : RecordId × Nat) => cmpCharList a.1.chars b.1.chars)
    ((buildIEEEDocIndex doc).orderedBibliography.map (fun (n, rec) => (rec.id, n)))

private theorem lookupNumber_eq_find (doc : IEEEDocument) (rid : RecordId) :
    (buildIEEEDocIndex doc).lookupNumber rid =
      (bstFind (fun k (p : RecordId × Nat) => cmpCharList k p.1.chars) rid.chars
        (bstOfSorted (docSortedNumPairs doc))).map Prod.snd := by
  change (bstFind (fun key (p : RecordId × Nat) => cmpCharList key.chars p.1.chars) rid
    (bstOfSorted (docSortedNumPairs doc))).map Prod.snd = _
  rw [bstFind_map_key CleanText.chars (fun k (p : RecordId × Nat) => cmpCharList k p.1.chars) rid]

theorem lookupNumber_of_mem_ordered (doc : IEEEDocument)
    (hNd : (doc.records.map IEEERecord.id).Nodup)
    {k : Nat} {r : IEEERecord}
    (h : (k, r) ∈ (buildIEEEDocIndex doc).orderedBibliography) :
    (buildIEEEDocIndex doc).lookupNumber r.id = some k := by
  let numPairs := (buildIEEEDocIndex doc).orderedBibliography.map (fun (n, rec) => (rec.id, n))
  have hPairsNd : (numPairs.map Prod.fst).Nodup := by
    have hEq : numPairs.map Prod.fst = (buildIEEEDocIndex doc).orderedBibliography.map (fun p => p.2.id) := by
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

theorem lookupNumber_injective (doc : IEEEDocument)
    (hNd : (doc.records.map IEEERecord.id).Nodup)
    {rid1 rid2 : RecordId} {k : Nat}
    (h1 : (buildIEEEDocIndex doc).lookupNumber rid1 = some k)
    (h2 : (buildIEEEDocIndex doc).lookupNumber rid2 = some k) :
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

theorem lookupNumber_none_of_not_ordered (doc : IEEEDocument) (rid : RecordId)
    (hMiss : ∀ p ∈ (buildIEEEDocIndex doc).orderedBibliography, p.2.id ≠ rid) :
    (buildIEEEDocIndex doc).lookupNumber rid = none := by
  rw [lookupNumber_eq_find]
  have hNone := bstFind_ofSorted_key_none cmpCharList (fun p : RecordId × Nat => p.1.chars)
    cmpCharList_eq_iff (docSortedNumPairs doc) rid.chars fun v hv hEq => by
      rcases List.mem_map.mp ((mem_mergeSort _ _ _).mp hv) with ⟨⟨k, r⟩, hr, hmk⟩
      have hv1 : v.1 = r.id := (congrArg Prod.fst hmk).symm
      exact hMiss (k, r) hr (hv1 ▸ cleanText_eq_of_chars hEq)
  rw [hNone]; rfl

theorem prepareClusterItems_sorted (idx : IEEEDocIndex) (items : List CitationItem) :
    isSortedBy (fun a b => cmpOptNat a.numOpt b.numOpt) (prepareClusterItems idx items) = true := by
  unfold prepareClusterItems; dsimp only
  apply isSortedBy_of_lex_fst
  exact mergeSort_sorted _ (fun a b => lexOrd_cmp_asymm cmpOptNat cmpOptNat_eq_iff cmpOptNat_asymm (cmpNat_asymm a.origIdx b.origIdx)) _

theorem parenthetical_no_en_dash_range_separator (b1 b2 : CleanText) (rest : List CleanText) :
    (intercalateCleanLinear (ct ", ") (b1 :: b2 :: rest)).chars =
      b1.chars ++ [',', ' '] ++ (intercalateCleanLinear (ct ", ") (b2 :: rest)).chars := by
  simp [intercalateCleanLinear, intersperseClean, concatCleanLinear, ct, CleanText.mkClean, List.append_assoc]

theorem narrativeLeadSegments_three_plus_et_al (r : IEEERecord) (a b c : CleanText)
    (rest : List CleanText)
    (hNames : ((r.creators.filterMap Core.FormatNormalize.normalizeContributor?).map contributorNarrativeName
        |>.filter (fun n => !n.isEmpty)) = a :: b :: c :: rest) :
    narrativeLeadSegments r = [.plain (CleanText.append a (ct " et al."))] := by
  unfold narrativeLeadSegments; simp [hNames]

theorem narrativeLeadSegments_two_authors_and (r : IEEERecord) (a b : CleanText)
    (hNoEtAl : r.hasEtAl = false)
    (hNames : ((r.creators.filterMap Core.FormatNormalize.normalizeContributor?).map contributorNarrativeName
        |>.filter (fun n => !n.isEmpty)) = [a, b]) :
    narrativeLeadSegments r = [.plain (concatCleanLinear [a, ct " and ", b])] := by
  unfold narrativeLeadSegments; simp [hNames, hNoEtAl]

theorem joinNamesIEEE_seven_plus_et_al (hasEtAl : Bool) (names : List CleanText)
    (first : CleanText) (rest : List CleanText)
    (hFilt : names.filter (fun n => !n.isEmpty) = first :: rest)
    (hLen : (first :: rest).length ≥ 7) :
    joinNamesIEEE hasEtAl names = CleanText.append first (ct " et al.") := by
  unfold joinNamesIEEE; rw [hFilt]
  cases rest with
  | nil => simp at hLen
  | cons _ _ =>
    simp; intro _ hLt; simp only [List.length_cons] at hLen; omega

theorem joinNamesIEEE_hasEtAl_true (names : List CleanText)
    (first : CleanText) (rest : List CleanText)
    (hFilt : names.filter (fun n => !n.isEmpty) = first :: rest) :
    joinNamesIEEE true names = CleanText.append first (ct " et al.") := by
  unfold joinNamesIEEE; rw [hFilt]; cases rest <;> simp

theorem joinNamesIEEE_six_authors_no_et_al (a b c d e f : CleanText)
    (ha : a.isEmpty = false) (hb : b.isEmpty = false) (hc : c.isEmpty = false)
    (hd : d.isEmpty = false) (he : e.isEmpty = false) (hf : f.isEmpty = false) :
    joinNamesIEEE false [a, b, c, d, e, f] =
      concatCleanLinear [intercalateCleanLinear (ct ", ") [a, b, c, d, e], ct ", and ", f] := by
  unfold joinNamesIEEE; simp [ha, hb, hc, hd, he, hf]

end CampCite.IEEE.Proofs
