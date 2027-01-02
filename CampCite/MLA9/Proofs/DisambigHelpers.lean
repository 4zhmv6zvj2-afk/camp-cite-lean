import CampCite.Core.OrderProofs
import CampCite.Core.SuffixProofs
import CampCite.MLA9.Ch06_Disambiguate

namespace CampCite.MLA9.Proofs

open CampCite.Core
open CampCite.MLA9

theorem cmpSurnameInit_eq_iff (a b : List Char × Option Char) :
    cmpSurnameInit a b = .eq ↔ a = b := by
  rcases a with ⟨s1, i1⟩; rcases b with ⟨s2, i2⟩
  simp [cmpSurnameInit, lexOrd_eq_iff, cmpCharList_eq_iff, cmpOptChar_eq_iff]

theorem cmpSurnameInit_asymm (a b : List Char × Option Char) :
    cmpSurnameInit a b = .lt ↔ cmpSurnameInit b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm (cmpOptChar_asymm a.2 b.2)

theorem cmpSurnameInit_trans (a b c : List Char × Option Char) :
    cmpSurnameInit a b = .lt → cmpSurnameInit b c = .lt → cmpSurnameInit a c = .lt :=
  lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans (cmpOptChar_trans a.2 b.2 c.2)

private theorem isSortedBy_tail {α : Type} {cmp : α → α → Ordering} {x : α} {xs : List α}
    (h : isSortedBy cmp (x :: xs) = true) : isSortedBy cmp xs = true := by
  cases xs with
  | nil => rfl
  | cons y ys => exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem sorted_fst_le_mem {κ ν : Type} (cmpK : κ → κ → Ordering)
    (hKEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hKTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt) :
    ∀ (x : κ × ν) (xs : List (κ × ν)),
      isSortedBy (fun a b : κ × ν => cmpK a.1 b.1) (x :: xs) = true →
      ∀ y ∈ xs, cmpK x.1 y.1 ≠ .gt
  | _, [], _, _, hy => by simp at hy
  | x, y :: ys, hS, z, hz => by
    simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hS
    rcases List.mem_cons.mp hz with rfl | hz'
    . exact hS.1
    . exact le_trans_of_strict cmpK hKEq hKTrans hS.1
        (sorted_fst_le_mem cmpK hKEq hKTrans y ys hS.2 z hz')

theorem mem_collectDifferingKeys_sound {κ ν : Type} [BEq κ] [LawfulBEq κ] [BEq ν] [LawfulBEq ν] :
    ∀ (xs : List (κ × ν)) (k : κ), k ∈ collectDifferingKeys xs →
      ∃ v1 v2, (k, v1) ∈ xs ∧ (k, v2) ∈ xs ∧ v1 ≠ v2
  | [], _, h => by simp [collectDifferingKeys] at h
  | [_], _, h => by simp [collectDifferingKeys] at h
  | (k1, v1) :: (k2, v2) :: rest, k, h => by
    unfold collectDifferingKeys at h
    split at h
    . rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hCond
      rcases List.mem_cons.mp h with rfl | hTail
      . exact ⟨v1, v2, List.mem_cons_self,
          List.mem_cons_of_mem _ (by rw [hCond.1]; exact List.mem_cons_self), hCond.2⟩
      . obtain ⟨w1, w2, hw1, hw2, hne⟩ := mem_collectDifferingKeys_sound ((k2, v2) :: rest) k hTail
        exact ⟨w1, w2, List.mem_cons_of_mem _ hw1, List.mem_cons_of_mem _ hw2, hne⟩
    . obtain ⟨w1, w2, hw1, hw2, hne⟩ := mem_collectDifferingKeys_sound ((k2, v2) :: rest) k h
      exact ⟨w1, w2, List.mem_cons_of_mem _ hw1, List.mem_cons_of_mem _ hw2, hne⟩

theorem mem_collectDifferingKeys_complete {κ ν : Type} [BEq κ] [LawfulBEq κ]
    [BEq ν] [LawfulBEq ν] (cmpK : κ → κ → Ordering)
    (hKEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hKAsymm : ∀ a b, cmpK a b = .lt ↔ cmpK b a = .gt)
    (hKTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt) :
    ∀ (xs : List (κ × ν)) (k : κ) (v1 v2 : ν),
      isSortedBy (fun a b : κ × ν => cmpK a.1 b.1) xs = true →
      (k, v1) ∈ xs → (k, v2) ∈ xs → v1 ≠ v2 →
      k ∈ collectDifferingKeys xs
  | [], _, _, _, _, h1, _, _ => by simp at h1
  | (_, _) :: rest, k, v1, v2, hS, h1, h2, hNe => by
    have hHeadDiff : ∀ (w1 w2 : ν) (r : List (κ × ν)),
        isSortedBy (fun a b : κ × ν => cmpK a.1 b.1) ((k, w1) :: r) = true →
        (k, w2) ∈ r → w1 ≠ w2 → k ∈ collectDifferingKeys ((k, w1) :: r) := by
      intro w1 w2 r
      induction r generalizing w1 with
      | nil => intro _ hm _; simp at hm
      | cons hd tl ih =>
        intro hSr hm hNw
        rcases hd with ⟨k2, u2⟩
        have hLe12 : cmpK k k2 ≠ .gt := by
          simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hSr
          exact hSr.1
        have hK2 : k = k2 := by
          rcases List.mem_cons.mp hm with hEq | hIn
          . exact (Prod.mk.inj hEq).1
          . have hLe2 : cmpK k2 k ≠ .gt :=
              sorted_fst_le_mem cmpK hKEq hKTrans (k2, u2) tl (isSortedBy_tail hSr) (k, w2) hIn
            cases hc : cmpK k k2 with
            | eq => exact (hKEq k k2).mp hc
            | gt => exact False.elim (hLe12 hc)
            | lt => exact False.elim (hLe2 ((hKAsymm k k2).mp hc))
        subst hK2
        unfold collectDifferingKeys
        by_cases hV : w1 = u2
        . subst hV
          rcases List.mem_cons.mp hm with hEq | hIn
          . exact False.elim (hNw (Prod.mk.inj hEq).2.symm)
          . have hRec := ih w1 (isSortedBy_tail hSr) hIn hNw
            simp [hRec]
        . have hCond : ((k == k) && (w1 != u2)) = true := by simp [hV]
          simp only [hCond, ↓reduceIte]
          exact List.mem_cons_self
    rcases List.mem_cons.mp h1 with h1Eq | h1Rest
    . rcases Prod.mk.inj h1Eq with ⟨rfl, rfl⟩
      rcases List.mem_cons.mp h2 with h2Eq | h2Rest
      . exact False.elim (hNe (Prod.mk.inj h2Eq).2.symm)
      . exact hHeadDiff v1 v2 rest hS h2Rest hNe
    . rcases List.mem_cons.mp h2 with h2Eq | h2Rest
      . rcases Prod.mk.inj h2Eq with ⟨rfl, rfl⟩
        exact hHeadDiff v2 v1 rest hS h1Rest hNe.symm
      . have hTail := mem_collectDifferingKeys_complete cmpK hKEq hKAsymm hKTrans
          rest k v1 v2 (isSortedBy_tail hS) h1Rest h2Rest hNe
        cases rest with
        | nil => simp [collectDifferingKeys] at hTail
        | cons r0 rs =>
          unfold collectDifferingKeys
          split
          . exact List.mem_cons_of_mem _ hTail
          . exact hTail

private theorem collectDifferingKeys_mem_fst {κ ν : Type} [BEq κ] [LawfulBEq κ] [BEq ν] :
    ∀ (xs : List (κ × ν)) (k : κ), k ∈ collectDifferingKeys xs → ∃ v, (k, v) ∈ xs
  | [], _, h => by simp [collectDifferingKeys] at h
  | [_], _, h => by simp [collectDifferingKeys] at h
  | (k1, v1) :: (k2, v2) :: rest, k, h => by
    unfold collectDifferingKeys at h
    split at h
    . rcases List.mem_cons.mp h with rfl | hT
      . exact ⟨v1, List.mem_cons_self⟩
      . obtain ⟨v, hv⟩ := collectDifferingKeys_mem_fst ((k2, v2) :: rest) k hT
        exact ⟨v, List.mem_cons_of_mem _ hv⟩
    . obtain ⟨v, hv⟩ := collectDifferingKeys_mem_fst ((k2, v2) :: rest) k h
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

private theorem isSortedBy_collectDifferingKeys {κ ν : Type} [BEq κ] [LawfulBEq κ] [BEq ν]
    (cmpK : κ → κ → Ordering)
    (hKEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hKTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt) :
    ∀ xs : List (κ × ν),
      isSortedBy (fun a b : κ × ν => cmpK a.1 b.1) xs = true →
      isSortedBy cmpK (collectDifferingKeys xs) = true
  | [], _ => rfl
  | [_], _ => rfl
  | (k1, v1) :: (k2, v2) :: rest, hS => by
    have hTailS := isSortedBy_collectDifferingKeys cmpK hKEq hKTrans ((k2, v2) :: rest) (isSortedBy_tail hS)
    unfold collectDifferingKeys
    split
    . cases hCd : collectDifferingKeys ((k2, v2) :: rest) with
      | nil => rfl
      | cons hd tl =>
        rw [hCd] at hTailS
        simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨?_, hTailS⟩
        have hMem : hd ∈ collectDifferingKeys ((k2, v2) :: rest) := by rw [hCd]; exact List.mem_cons_self
        obtain ⟨vh, hvh⟩ := collectDifferingKeys_mem_fst ((k2, v2) :: rest) hd hMem
        exact sorted_fst_le_mem cmpK hKEq hKTrans (k1, v1) ((k2, v2) :: rest) hS (hd, vh) hvh
    . exact hTailS

private theorem mem_dedupFirstByKeyGo_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (prev : α) (xs : List α) {x : α}, x ∈ xs → x ≠ prev → x ∈ dedupFirstByKeyGo id prev xs
  | _, [], _, h, _ => by simp at h
  | prev, y :: ys, x, hx, hNe => by
    unfold dedupFirstByKeyGo
    by_cases hy : y = prev
    . rw [hy] at hx ⊢
      simp only [id_eq, beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hys
      . exact False.elim (hNe rfl)
      . exact mem_dedupFirstByKeyGo_of_mem prev ys hys hNe
    . have hby : (id y == prev) = false := beq_false_of_ne hy
      simp only [hby, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      . exact Or.inl rfl
      . by_cases hxy : x = y
        . exact Or.inl hxy
        . exact Or.inr (mem_dedupFirstByKeyGo_of_mem y ys hys hxy)

private theorem mem_dedupFirstByKey_iff {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) : x ∈ dedupFirstByKey id xs ↔ x ∈ xs := by
  constructor
  . exact mem_dedupFirstByKey_imp id xs
  . intro hx
    cases xs with
    | nil => simp at hx
    | cons a as =>
      simp only [dedupFirstByKey, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | has
      . exact Or.inl rfl
      . by_cases hxa : x = a
        . exact Or.inl hxa
        . exact Or.inr (mem_dedupFirstByKeyGo_of_mem a as has hxa)

private theorem dedupFirstByKeyGo_sublist {α : Type} [BEq α] (prev : α) :
    ∀ xs : List α, List.Sublist (dedupFirstByKeyGo id prev xs) xs
  | [] => .slnil
  | y :: ys => by
    unfold dedupFirstByKeyGo
    dsimp only [id_eq]
    split
    . exact (dedupFirstByKeyGo_sublist prev ys).cons y
    . exact (dedupFirstByKeyGo_sublist y ys).cons_cons y

private theorem dedupFirstByKey_sublist {α : Type} [BEq α] :
    ∀ xs : List α, List.Sublist (dedupFirstByKey id xs) xs
  | [] => .slnil
  | x :: xs => (dedupFirstByKeyGo_sublist x xs).cons_cons x

private theorem isSortedBy_sublist {α : Type} (cmp : α → α → Ordering)
    (hEq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    {xs ys : List α} (hSub : List.Sublist xs ys) (hS : isSortedBy cmp ys = true) :
    isSortedBy cmp xs = true := by
  induction hSub with
  | slnil => rfl
  | cons a _ ih => exact ih (isSortedBy_tail hS)
  | cons_cons a hSub ih =>
    rename_i l1 l2
    have hTail := ih (isSortedBy_tail hS)
    cases l1 with
    | nil => rfl
    | cons b bs =>
      simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, hTail⟩
      have hbMem : b ∈ l2 := hSub.subset List.mem_cons_self
      have hAll : ∀ z ∈ l2, cmp a z ≠ .gt := by
        clear hSub ih hTail hbMem b bs
        induction l2 generalizing a with
        | nil => intro _ hz; simp at hz
        | cons y ys ihl =>
          intro z hz
          simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hS
          rcases List.mem_cons.mp hz with rfl | hz'
          . exact hS.1
          . exact le_trans_of_strict cmp hEq hTrans hS.1 (ihl y hS.2 z hz')
      exact hAll b hbMem

theorem bstFind_differing_complete {κ ν : Type} [BEq κ] [LawfulBEq κ] [BEq ν] [LawfulBEq ν]
    (cmpK : κ → κ → Ordering) (cmpV : ν → ν → Ordering)
    (hKEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (hKAsymm : ∀ a b, cmpK a b = .lt ↔ cmpK b a = .gt)
    (hKTrans : ∀ a b c, cmpK a b = .lt → cmpK b c = .lt → cmpK a c = .lt)
    (hVAsymm : ∀ a b, cmpV a b = .lt ↔ cmpV b a = .gt)
    (pairs : List (κ × ν)) (k : κ) (v1 v2 : ν)
    (h1 : (k, v1) ∈ pairs) (h2 : (k, v2) ∈ pairs) (hNe : v1 ≠ v2) :
    (bstFind cmpK k (bstOfSorted (dedupFirstByKey id (collectDifferingKeys
      (mergeSort (fun a b => lexOrd (cmpK a.1 b.1) (cmpV a.2 b.2)) pairs))))).isSome = true := by
  let cmpPair := fun a b : κ × ν => lexOrd (cmpK a.1 b.1) (cmpV a.2 b.2)
  have hPairAsymm : ∀ a b, cmpPair a b = .lt ↔ cmpPair b a = .gt := fun a b =>
    lexOrd_cmp_asymm cmpK hKEq hKAsymm (hVAsymm a.2 b.2)
  let sorted := mergeSort cmpPair pairs
  have hSortedPair : isSortedBy cmpPair sorted = true := mergeSort_sorted cmpPair hPairAsymm pairs
  have hSortedFst : isSortedBy (fun a b : κ × ν => cmpK a.1 b.1) sorted = true :=
    isSortedBy_of_lex_fst (fun a b => cmpK a.1 b.1) (fun a b => cmpV a.2 b.2) sorted hSortedPair
  have h1S : (k, v1) ∈ sorted := (mem_mergeSort cmpPair _ pairs).mpr h1
  have h2S : (k, v2) ∈ sorted := (mem_mergeSort cmpPair _ pairs).mpr h2
  have hInDiff : k ∈ collectDifferingKeys sorted :=
    mem_collectDifferingKeys_complete cmpK hKEq hKAsymm hKTrans sorted k v1 v2 hSortedFst h1S h2S hNe
  have hInDedup : k ∈ dedupFirstByKey id (collectDifferingKeys sorted) :=
    (mem_dedupFirstByKey_iff _ k).mpr hInDiff
  have hDiffSorted : isSortedBy cmpK (collectDifferingKeys sorted) = true :=
    isSortedBy_collectDifferingKeys cmpK hKEq hKTrans sorted hSortedFst
  have hDedupSorted : isSortedBy cmpK (dedupFirstByKey id (collectDifferingKeys sorted)) = true :=
    isSortedBy_sublist cmpK hKEq hKTrans (dedupFirstByKey_sublist _) hDiffSorted
  obtain ⟨w, hw, _, _⟩ := bstFind_ofSorted_complete cmpK cmpK
    (fun _ _ _ => le_trans_of_strict cmpK hKEq hKTrans)
    (fun _ _ _ => lt_of_lt_of_le_strict cmpK hKEq hKTrans)
    (fun _ _ _ => gt_of_gt_of_le_strict cmpK hKEq hKAsymm hKTrans)
    (dedupFirstByKey id (collectDifferingKeys sorted)) hDedupSorted k k hInDedup ((hKEq k k).mpr rfl)
  rw [hw]
  rfl

theorem bstFind_differing_sound {κ ν : Type} [BEq κ] [LawfulBEq κ] [BEq ν] [LawfulBEq ν]
    (cmpK : κ → κ → Ordering) (cmpV : ν → ν → Ordering)
    (hKEq : ∀ a b, cmpK a b = .eq ↔ a = b)
    (pairs : List (κ × ν)) (k : κ)
    (hSome : (bstFind cmpK k (bstOfSorted (dedupFirstByKey id (collectDifferingKeys
      (mergeSort (fun a b => lexOrd (cmpK a.1 b.1) (cmpV a.2 b.2)) pairs))))).isSome = true) :
    ∃ v1 v2, (k, v1) ∈ pairs ∧ (k, v2) ∈ pairs ∧ v1 ≠ v2 := by
  cases hFind : bstFind cmpK k (bstOfSorted (dedupFirstByKey id (collectDifferingKeys
      (mergeSort (fun a b => lexOrd (cmpK a.1 b.1) (cmpV a.2 b.2)) pairs)))) with
  | none => simp [hFind] at hSome
  | some w =>
    have ⟨hm, heq⟩ := bstFind_ofSorted_sound cmpK _ k w hFind
    have hkw : k = w := (hKEq k w).mp heq
    subst hkw
    have hInDiff := (mem_dedupFirstByKey_iff _ k).mp hm
    obtain ⟨v1, v2, hv1, hv2, hNe⟩ := mem_collectDifferingKeys_sound _ k hInDiff
    exact ⟨v1, v2, (mem_mergeSort _ _ pairs).mp hv1, (mem_mergeSort _ _ pairs).mp hv2, hNe⟩

end CampCite.MLA9.Proofs
