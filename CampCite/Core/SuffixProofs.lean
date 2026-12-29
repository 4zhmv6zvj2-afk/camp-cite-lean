import CampCite.Core.SuffixGroups

namespace CampCite.Core

private theorem assignGroupSuffixesGo_fst_map {α : Type} (idOf : α → RecordId) :
    ∀ (i : Nat) (grp : List α), (assignGroupSuffixesGo idOf i grp).map Prod.fst = grp.map idOf
  | _, [] => rfl
  | i, _ :: rest => by
    simp [assignGroupSuffixesGo, assignGroupSuffixesGo_fst_map idOf (i + 1) rest]

private theorem assignGroupSuffixesBy_fst_map {α : Type} (idOf : α → RecordId) (grp : List α) :
    (assignGroupSuffixesBy idOf grp).1.map Prod.fst = grp.map idOf := by
  unfold assignGroupSuffixesBy
  by_cases h : grp.length <= 1
  . simp [h, List.map_map, Function.comp_def]
  . simp [h, assignGroupSuffixesGo_fst_map]

private theorem collectSuffixRuns_fst_map {α κ : Type} [BEq κ] (keyOf : α → κ) (idOf : α → RecordId) :
    ∀ (k : κ) (acc rest : List α),
      (collectSuffixRuns keyOf idOf k acc rest).1.map Prod.fst = (acc.reverse ++ rest).map idOf
  | _, acc, [] => by simp [collectSuffixRuns, assignGroupSuffixesBy_fst_map]
  | k, acc, y :: ys => by
    unfold collectSuffixRuns
    split
    . rw [collectSuffixRuns_fst_map keyOf idOf k (y :: acc) ys]
      simp [List.reverse_cons, List.append_assoc]
    . simp only [List.map_append, assignGroupSuffixesBy_fst_map,
        collectSuffixRuns_fst_map keyOf idOf (keyOf y) [y] ys,
        List.reverse_singleton, List.singleton_append, List.map_cons]

theorem splitAndAssignGroupsBy_fst_map {α κ : Type} [BEq κ] (keyOf : α → κ) (idOf : α → RecordId)
    (xs : List α) : (splitAndAssignGroupsBy keyOf idOf xs).1.map Prod.fst = xs.map idOf := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simpa [splitAndAssignGroupsBy] using collectSuffixRuns_fst_map keyOf idOf (keyOf x) [x] xs

private theorem mem_assignGroupSuffixesGo {α : Type} (idOf : α → RecordId) :
    ∀ (i : Nat) (grp : List α) (rid : RecordId) (suf : Option Char),
      (rid, suf) ∈ assignGroupSuffixesGo idOf i grp →
      ∃ (j : Nat) (hj : j < grp.length), idOf grp[j] = rid ∧ suf = suffixChar? (i + j)
  | _, [], _, _, h => by simp [assignGroupSuffixesGo] at h
  | i, _ :: rest, rid, suf, h => by
    simp only [assignGroupSuffixesGo, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hRest
    . exact ⟨0, by simp, rfl, by simp⟩
    . obtain ⟨j, hj, hid, hsuf⟩ := mem_assignGroupSuffixesGo idOf (i + 1) rest rid suf hRest
      exact ⟨j + 1, by simp; omega, hid, by rw [hsuf]; congr 1; omega⟩

private theorem exists_mem_assign_of_mem {α : Type} (idOf : α → RecordId) (grp : List α)
    (a : α) (ha : a ∈ grp) :
    ∃ suf, (idOf a, suf) ∈ (assignGroupSuffixesBy idOf grp).1 := by
  have hMem : idOf a ∈ (assignGroupSuffixesBy idOf grp).1.map Prod.fst := by
    rw [assignGroupSuffixesBy_fst_map]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
  obtain ⟨⟨p1, p2⟩, hp, hEq⟩ := List.mem_map.mp hMem
  dsimp only at hEq
  subst hEq
  exact ⟨p2, hp⟩

private theorem isSortedBy_drop_prefix {α : Type} (cmp : α → α → Ordering) :
    ∀ (l tail : List α), isSortedBy cmp (l ++ tail) = true → isSortedBy cmp tail = true
  | [], _, h => h
  | [_], [], _ => rfl
  | [_], _ :: _, h => (Bool.and_eq_true _ _ |>.mp h).2
  | _ :: u2 :: us, tail, h => isSortedBy_drop_prefix cmp (u2 :: us) tail (Bool.and_eq_true _ _ |>.mp h).2

private theorem isSortedBy_last_le_head {α : Type} (cmp : α → α → Ordering) :
    ∀ (l : List α) (y : α) (ys : List α),
      isSortedBy cmp (l ++ y :: ys) = true →
      ∀ hne : l ≠ [], cmp (l.getLast hne) y ≠ .gt
  | [], _, _, _, hne => False.elim (hne rfl)
  | [_], _, _, h, _ => by
    simp only [List.singleton_append, isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1
  | _ :: u2 :: us, y, ys, h, _ =>
    isSortedBy_last_le_head cmp (u2 :: us) y ys (Bool.and_eq_true _ _ |>.mp h).2 (by simp)

private theorem isSortedBy_head_le_all {α κ : Type} (cmpK : κ → κ → Ordering) (keyOf : α → κ)
    (hEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt) :
    ∀ (w : α) (ws : List α), isSortedBy (fun a b => cmpK (keyOf a) (keyOf b)) (w :: ws) = true →
      ∀ z ∈ ws, cmpK (keyOf w) (keyOf z) ≠ .gt
  | _, [], _, _, hz => by simp at hz
  | w, w2 :: ws2, hw, z, hz => by
    simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    rcases List.mem_cons.mp hz with rfl | hz'
    . exact hw.1
    . exact le_trans_of_strict cmpK hEq hTrans hw.1
        (isSortedBy_head_le_all cmpK keyOf hEq hTrans w2 ws2 hw.2 z hz')

private theorem collectSuffixRuns_exists_of_sorted {α κ : Type} [BEq κ] [LawfulBEq κ]
    (cmpK : κ → κ → Ordering)
    (hEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt)
    (keyOf : α → κ) (idOf : α → RecordId) :
    ∀ (k0 : κ) (acc rest : List α),
      acc ≠ [] →
      (∀ x ∈ acc, keyOf x = k0) →
      isSortedBy (fun a b => cmpK (keyOf a) (keyOf b)) (acc.reverse ++ rest) = true →
      ∀ a ∈ acc.reverse ++ rest,
        ∃ suf, (idOf a, suf) ∈ (collectSuffixRuns keyOf idOf k0 acc rest).1 ∧
               (idOf a, suf) ∈ (assignGroupSuffixesBy idOf
                 ((acc.reverse ++ rest).filter (fun x => keyOf x == keyOf a))).1
  | k0, acc, [], _, hAccK, _, a, ha => by
    simp only [List.append_nil] at ha ⊢
    have hka : keyOf a = k0 := hAccK a (List.mem_reverse.mp ha)
    have hFilt : acc.reverse.filter (fun x => keyOf x == keyOf a) = acc.reverse := by
      rw [hka]
      exact List.filter_eq_self.mpr fun x hx => beq_iff_eq.mpr (hAccK x (List.mem_reverse.mp hx))
    rw [hFilt]
    obtain ⟨suf, hp⟩ := exists_mem_assign_of_mem idOf acc.reverse a ha
    exact ⟨suf, by simpa [collectSuffixRuns] using hp, hp⟩
  | k0, acc, y :: ys, hAccNe, hAccK, hSort, a, ha => by
    unfold collectSuffixRuns
    by_cases hky : (keyOf y == k0) = true
    . simp only [hky, ↓reduceIte]
      have hEqApp : (y :: acc).reverse ++ ys = acc.reverse ++ y :: ys := by
        simp [List.reverse_cons, List.append_assoc]
      have hRes := collectSuffixRuns_exists_of_sorted cmpK hEq hTrans keyOf idOf
        k0 (y :: acc) ys (by simp)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          . exact beq_iff_eq.mp hky
          . exact hAccK x hx')
        (by rw [hEqApp]; exact hSort) a (by rw [hEqApp]; exact ha)
      rwa [hEqApp] at hRes
    . have hkyf : (keyOf y == k0) = false := Bool.eq_false_iff.mpr hky
      simp only [hkyf, Bool.false_eq_true, ↓reduceIte]
      have hNeY : keyOf y ≠ k0 := fun h => hky (beq_iff_eq.mpr h)
      have hRevNe : acc.reverse ≠ [] := fun h => hAccNe (List.reverse_eq_nil_iff.mp h)
      have hH0LeY := isSortedBy_last_le_head (fun u v => cmpK (keyOf u) (keyOf v))
        acc.reverse y ys hSort hRevNe
      have hh0K : keyOf (acc.reverse.getLast hRevNe) = k0 :=
        hAccK _ (List.mem_reverse.mp (List.getLast_mem hRevNe))
      have hK0LtY : cmpK k0 (keyOf y) = .lt := by
        rw [hh0K] at hH0LeY
        cases hc : cmpK k0 (keyOf y) with
        | lt => rfl
        | gt => exact False.elim (hH0LeY hc)
        | eq => exact False.elim (hNeY ((hEq k0 (keyOf y)).mp hc).symm)
      have hTailSort := isSortedBy_drop_prefix (fun u v => cmpK (keyOf u) (keyOf v))
        acc.reverse (y :: ys) hSort
      have hRestNeK0 : ∀ z ∈ y :: ys, keyOf z ≠ k0 := fun z hz hzk => by
        have hYLeZ : cmpK (keyOf y) (keyOf z) ≠ .gt := by
          cases hz with
          | head => rw [(hEq _ _).mpr rfl]; decide
          | tail _ hz' =>
            exact isSortedBy_head_le_all cmpK keyOf hEq hTrans y ys hTailSort z hz'
        have hlt := lt_of_lt_of_le_strict cmpK hEq hTrans hK0LtY hYLeZ
        rw [hzk, (hEq _ _).mpr rfl] at hlt
        cases hlt
      rcases List.mem_append.mp ha with haAcc | haRest
      . have hka : keyOf a = k0 := hAccK a (List.mem_reverse.mp haAcc)
        have hFilt : (acc.reverse ++ y :: ys).filter (fun x => keyOf x == keyOf a) = acc.reverse := by
          rw [List.filter_append, hka,
            List.filter_eq_self.mpr fun x hx => beq_iff_eq.mpr (hAccK x (List.mem_reverse.mp hx)),
            List.filter_eq_nil_iff.mpr fun z hz hbeq => hRestNeK0 z hz (beq_iff_eq.mp hbeq),
            List.append_nil]
        rw [hFilt]
        obtain ⟨suf, hp⟩ := exists_mem_assign_of_mem idOf acc.reverse a haAcc
        exact ⟨suf, List.mem_append_left _ hp, hp⟩
      . have hkaNe : keyOf a ≠ k0 := hRestNeK0 a haRest
        have hFilt : (acc.reverse ++ y :: ys).filter (fun x => keyOf x == keyOf a) =
            (y :: ys).filter (fun x => keyOf x == keyOf a) := by
          rw [List.filter_append,
            List.filter_eq_nil_iff.mpr fun x hx hbeq =>
              hkaNe ((beq_iff_eq.mp hbeq).symm.trans (hAccK x (List.mem_reverse.mp hx))),
            List.nil_append]
        rw [hFilt]
        have hRes := collectSuffixRuns_exists_of_sorted cmpK hEq hTrans keyOf idOf
          (keyOf y) [y] ys (by simp) (by simp) hTailSort a haRest
        obtain ⟨suf, hs1, hs2⟩ := hRes
        exact ⟨suf, List.mem_append_right _ hs1, hs2⟩

theorem suffixMap_lookup_group {α κ : Type} [BEq κ] [LawfulBEq κ]
    (cmpK : κ → κ → Ordering)
    (hEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt)
    (keyOf : α → κ) (idOf : α → RecordId) (items : List α)
    (hSorted : isSortedBy (fun a b => cmpK (keyOf a) (keyOf b)) items = true)
    (hNodup : (items.map idOf).Nodup) (a : α) (ha : a ∈ items) :
    ∃ suf,
      bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
        (idOf a).chars (buildSuffixMapBy keyOf idOf items).1 = some (idOf a, suf) ∧
      (idOf a, suf) ∈ (assignGroupSuffixesBy idOf (items.filter (fun x => keyOf x == keyOf a))).1 := by
  have hEx : ∃ suf, (idOf a, suf) ∈ (splitAndAssignGroupsBy keyOf idOf items).1 ∧
      (idOf a, suf) ∈ (assignGroupSuffixesBy idOf (items.filter (fun x => keyOf x == keyOf a))).1 := by
    cases items with
    | nil => simp at ha
    | cons x xs =>
      simpa [splitAndAssignGroupsBy] using
        collectSuffixRuns_exists_of_sorted cmpK hEq hTrans keyOf idOf
          (keyOf x) [x] xs (by simp) (by simp) hSorted a ha
  obtain ⟨suf, hInPairs, hInGrp⟩ := hEx
  unfold buildSuffixMapBy
  dsimp only
  have hPairsFstNd : ((splitAndAssignGroupsBy keyOf idOf items).1.map Prod.fst).Nodup := by
    rw [splitAndAssignGroupsBy_fst_map]; exact hNodup
  have hFind := recordMap_lookup_complete (splitAndAssignGroupsBy keyOf idOf items).1
    hPairsFstNd (idOf a) suf hInPairs
  rw [Option.map_eq_some_iff] at hFind
  obtain ⟨⟨rid', suf'⟩, hBst, hEqSuf⟩ := hFind
  dsimp only at hEqSuf
  subst hEqSuf
  have ⟨_, hCmp⟩ := bstFind_ofSorted_sound _ _ _ _ hBst
  have hEqId : rid' = idOf a := (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp hCmp)).symm
  subst hEqId
  exact ⟨suf', hBst, hInGrp⟩

theorem suffixMap_singleton_none {α κ : Type} [BEq κ] [LawfulBEq κ]
    (cmpK : κ → κ → Ordering)
    (hEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt)
    (keyOf : α → κ) (idOf : α → RecordId) (items : List α)
    (hSorted : isSortedBy (fun a b => cmpK (keyOf a) (keyOf b)) items = true)
    (hNodup : (items.map idOf).Nodup) (a : α) (ha : a ∈ items)
    (hSingle : (items.filter (fun x => keyOf x == keyOf a)).length ≤ 1) :
    (match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
        (idOf a).chars (buildSuffixMapBy keyOf idOf items).1 with
      | some (_, suf) => suf
      | none => none) = none := by
  obtain ⟨suf, hFind, hInGrp⟩ :=
    suffixMap_lookup_group cmpK hEq hTrans keyOf idOf items hSorted hNodup a ha
  rw [hFind]
  have hUnfold : (assignGroupSuffixesBy idOf (items.filter (fun x => keyOf x == keyOf a))).1 =
      (items.filter (fun x => keyOf x == keyOf a)).map fun it => (idOf it, none) := by
    unfold assignGroupSuffixesBy
    simp [show (items.filter (fun x => keyOf x == keyOf a)).length <= 1 by omega]
  rw [hUnfold, List.mem_map] at hInGrp
  obtain ⟨_, _, hEqP⟩ := hInGrp
  injection hEqP with _ hSuf
  exact hSuf.symm

theorem suffixMap_group_unique {α κ : Type} [BEq κ] [LawfulBEq κ]
    (cmpK : κ → κ → Ordering)
    (hEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt)
    (keyOf : α → κ) (idOf : α → RecordId) (items : List α)
    (hSorted : isSortedBy (fun a b => cmpK (keyOf a) (keyOf b)) items = true)
    (hNodup : (items.map idOf).Nodup)
    (a1 a2 : α) (ha1 : a1 ∈ items) (ha2 : a2 ∈ items)
    (hSameKey : keyOf a1 = keyOf a2) (hNeId : idOf a1 ≠ idOf a2)
    (hSmall : (items.filter (fun x => keyOf x == keyOf a1)).length ≤ 26) :
    let getSuf := fun rid : RecordId =>
      match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
          rid.chars (buildSuffixMapBy keyOf idOf items).1 with
      | some (_, suf) => suf
      | none => none
    (getSuf (idOf a1)).isSome = true ∧ (getSuf (idOf a2)).isSome = true ∧
      getSuf (idOf a1) ≠ getSuf (idOf a2) := by
  let grp := items.filter (fun x => keyOf x == keyOf a1)
  obtain ⟨s1, hf1, hg1⟩ := suffixMap_lookup_group cmpK hEq hTrans keyOf idOf items hSorted hNodup a1 ha1
  obtain ⟨s2, hf2, hg2⟩ := suffixMap_lookup_group cmpK hEq hTrans keyOf idOf items hSorted hNodup a2 ha2
  rw [← hSameKey] at hg2
  have hMulti : ¬(grp.length <= 1) := by
    have hm1 : a1 ∈ grp := List.mem_filter.mpr ⟨ha1, beq_iff_eq.mpr rfl⟩
    have hm2 : a2 ∈ grp := List.mem_filter.mpr ⟨ha2, beq_iff_eq.mpr hSameKey.symm⟩
    intro hle
    cases hG : grp with
    | nil => simp [hG] at hm1
    | cons _ xs =>
      cases xs with
      | nil =>
        simp [hG] at hm1 hm2
        subst hm1; subst hm2; exact hNeId rfl
      | cons _ _ => rw [hG] at hle; simp at hle
  have hUnfold : ∀ {g : List α}, ¬(g.length <= 1) →
      (assignGroupSuffixesBy idOf g).1 = assignGroupSuffixesGo idOf 0 g := fun h => by
    unfold assignGroupSuffixesBy; simp [h]
  rw [hUnfold hMulti] at hg1 hg2
  obtain ⟨j1, hj1, hid1, hs1⟩ := mem_assignGroupSuffixesGo idOf 0 grp (idOf a1) s1 hg1
  obtain ⟨j2, hj2, hid2, hs2⟩ := mem_assignGroupSuffixesGo idOf 0 grp (idOf a2) s2 hg2
  have hlt1 : j1 < 26 := Nat.lt_of_lt_of_le hj1 hSmall
  have hlt2 : j2 < 26 := Nat.lt_of_lt_of_le hj2 hSmall
  have hs1' : s1 = some (suffixChar j1) := by simpa [suffixChar?, hlt1] using hs1
  have hs2' : s2 = some (suffixChar j2) := by simpa [suffixChar?, hlt2] using hs2
  dsimp only
  rw [hf1, hf2]
  refine ⟨by simp [hs1'], by simp [hs2'], ?_⟩
  intro hEqSuf
  rw [hs1', hs2'] at hEqSuf
  have hjEq := coreSuffixChar_injective j1 j2 hlt1 hlt2 (Option.some.inj hEqSuf)
  subst hjEq
  exact hNeId (hid1.symm.trans hid2)

theorem suffixMap_missing_none {α κ : Type} [BEq κ]
    (keyOf : α → κ) (idOf : α → RecordId) (items : List α)
    (rid : RecordId) (hMiss : ∀ a ∈ items, idOf a ≠ rid) :
    (match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
        rid.chars (buildSuffixMapBy keyOf idOf items).1 with
      | some (_, suf) => suf
      | none => none) = none := by
  unfold buildSuffixMapBy
  dsimp only
  have hNone := bstFind_ofSorted_key_none cmpCharList (fun p : RecordId × Option Char => p.1.chars)
    cmpCharList_eq_iff
    (dedupFirstByKey (fun p => p.1.chars)
      (mergeSort (fun a b => cmpCharList a.1.chars b.1.chars)
        (splitAndAssignGroupsBy keyOf idOf items).1))
    rid.chars fun p hp hch => by
      have hInMap : p.1 ∈ (splitAndAssignGroupsBy keyOf idOf items).1.map Prod.fst :=
        List.mem_map.mpr ⟨p, (mem_mergeSort _ p _).mp (mem_dedupFirstByKey_imp _ _ hp), rfl⟩
      rw [splitAndAssignGroupsBy_fst_map] at hInMap
      obtain ⟨a, ha, hIdEq⟩ := List.mem_map.mp hInMap
      exact hMiss a ha (hIdEq.trans (cleanText_eq_of_chars hch))
  rw [hNone]

theorem suffixChar?_lt_26_isSome (i : Nat) (h : i < 26) :
    (suffixChar? i).isSome = true := by
  simp [suffixChar?, h]

theorem suffixChar?_ge_26_isNone (i : Nat) (h : i ≥ 26) :
    suffixChar? i = none := by
  have hNot : ¬(i < 26) := by omega
  simp [suffixChar?, hNot]

theorem recordMap_lookup_sound {α : Type} (pairs : List (RecordId × α))
    (rid : RecordId) (v : α)
    (hFound : (bstFind (fun k (e : RecordId × α) => cmpCharList k e.1.chars) rid.chars
      (bstOfSorted (dedupFirstByKey (fun p => p.1.chars)
        (mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs)))).map Prod.snd = some v) :
    (rid, v) ∈ pairs := by
  rw [Option.map_eq_some_iff] at hFound
  obtain ⟨⟨rid', v'⟩, hBst, hEqV⟩ := hFound
  dsimp only at hEqV
  subst hEqV
  have ⟨hMem, hCmp⟩ := bstFind_ofSorted_sound _ _ _ _ hBst
  have hInPairs := (mem_mergeSort _ _ _).mp
    (mem_dedupFirstByKey_imp (fun p : RecordId × α => p.1.chars) _ hMem)
  have hEqId : rid' = rid := (cleanText_eq_of_chars ((cmpCharList_eq_iff _ _).mp hCmp)).symm
  subst hEqId
  exact hInPairs

end CampCite.Core