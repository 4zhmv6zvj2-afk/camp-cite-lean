import CampCite.Core.OrderProofs
import CampCite.Vancouver.InText_Numbering

namespace CampCite.Vancouver.Proofs

open CampCite.Core
open CampCite.Vancouver

theorem bstFind_map_key {α κ₁ κ₂ : Type} (f : κ₁ → κ₂) (c : κ₂ → α → Ordering)
    (k : κ₁) : ∀ t : BST α,
      bstFind (fun x a => c (f x) a) k t = bstFind c (f k) t
  | .leaf => rfl
  | .node l v r => by
    unfold bstFind
    cases c (f k) v with
    | eq => rfl
    | lt => exact bstFind_map_key f c k l
    | gt => exact bstFind_map_key f c k r

private theorem splitUniqueAndDupAux_mem_left :
    ∀ (rest : List VancouverRecord) (cur : VancouverRecord) (revUniq : List VancouverRecord)
      (revDup : List RecordId) {r : VancouverRecord},
      r ∈ (splitUniqueAndDupAux cur false revUniq revDup rest).1 ∨
      r ∈ (splitUniqueAndDupAux cur true revUniq revDup rest).1 →
      r ∈ revUniq ∨ r = cur ∨ r ∈ rest
  | [], cur, revUniq, _, r, h => by
    simp only [splitUniqueAndDupAux, List.mem_reverse] at h
    rcases h with h1 | hU
    . rcases List.mem_cons.mp h1 with rfl | hU
      . exact Or.inr (Or.inl rfl)
      . exact Or.inl hU
    . exact Or.inl hU
  | x :: rest, cur, revUniq, revDup, r, h => by
    unfold splitUniqueAndDupAux at h
    by_cases hEq : (x.id == cur.id) = true
    . simp only [hEq, ↓reduceIte, or_self] at h
      have hRec := splitUniqueAndDupAux_mem_left rest cur revUniq revDup (Or.inr h)
      rcases hRec with hU | rfl | hR
      . exact Or.inl hU
      . exact Or.inr (Or.inl rfl)
      . exact Or.inr (Or.inr (List.mem_cons_of_mem x hR))
    . simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      rcases h with hF | hT
      . have hRec := splitUniqueAndDupAux_mem_left rest x (cur :: revUniq) revDup (Or.inl hF)
        rcases hRec with hU | rfl | hR
        . rcases List.mem_cons.mp hU with rfl | hU'
          . exact Or.inr (Or.inl rfl)
          . exact Or.inl hU'
        . exact Or.inr (Or.inr List.mem_cons_self)
        . exact Or.inr (Or.inr (List.mem_cons_of_mem x hR))
      . have hRec := splitUniqueAndDupAux_mem_left rest x revUniq (cur.id :: revDup) (Or.inl hT)
        rcases hRec with hU | rfl | hR
        . exact Or.inl hU
        . exact Or.inr (Or.inr List.mem_cons_self)
        . exact Or.inr (Or.inr (List.mem_cons_of_mem x hR))

theorem splitUniqueAndDup_mem_left (rs : List VancouverRecord) {r : VancouverRecord}
    (h : r ∈ (splitUniqueAndDup rs).1) : r ∈ rs := by
  cases rs with
  | nil => simp [splitUniqueAndDup] at h
  | cons x rest =>
    have hRec := splitUniqueAndDupAux_mem_left rest x [] [] (Or.inl h)
    rcases hRec with hNil | rfl | hR
    . simp at hNil
    . exact List.mem_cons_self
    . exact List.mem_cons_of_mem x hR

private theorem splitUniqueAndDupAux_of_nodup :
    ∀ (rest : List VancouverRecord) (cur : VancouverRecord) (revUniq : List VancouverRecord) (revDup : List RecordId),
      cur.id ∉ rest.map VancouverRecord.id →
      (rest.map VancouverRecord.id).Nodup →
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

theorem splitUniqueAndDup_of_nodup (rs : List VancouverRecord)
    (hNd : (rs.map VancouverRecord.id).Nodup) :
    splitUniqueAndDup rs = (rs, []) := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    simpa [splitUniqueAndDup] using splitUniqueAndDupAux_of_nodup rest r [] [] hNd.1 hNd.2

def cmpOcc (a b : RecordId × Nat) : Ordering :=
  Core.lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2)

theorem cmpOcc_asymm (a b : RecordId × Nat) :
    cmpOcc a b = .lt ↔ cmpOcc b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm (cmpNat_asymm a.2 b.2)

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

private theorem dedupGo_nodup :
    ∀ (prev : RecordId) (xs : List (RecordId × Nat)),
      isSortedBy cmpOcc xs = true →
      (∀ z ∈ xs, cmpCharList prev.chars z.1.chars ≠ .gt) →
      prev ∉ (dedupFirstByKeyGo Prod.fst prev xs).map Prod.fst ∧
      ((dedupFirstByKeyGo Prod.fst prev xs).map Prod.fst).Nodup
  | _, [], _, _ => by simp [dedupFirstByKeyGo]
  | prev, (r0, p0) :: rest, hS, hLe => by
    have hS_rest := isSortedBy_tail cmpOcc (r0, p0) rest hS
    have hR0Le := isSortedBy_mem_le cmpOcc cmpOcc_le_trans hS
    unfold dedupFirstByKeyGo; dsimp only
    by_cases hEq : (r0 == prev) = true
    . simp only [hEq, ↓reduceIte]
      exact dedupGo_nodup prev rest hS_rest (fun z hz => hLe z (List.mem_cons_of_mem _ hz))
    . simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or, List.nodup_cons]
      have hR0NeP : r0 ≠ prev := fun h => hEq (beq_iff_eq.mpr h)
      have hR0Key : ∀ z ∈ rest, cmpCharList r0.chars z.1.chars ≠ .gt := fun z hz hGt => by
        have hOrd := hR0Le z hz; unfold cmpOcc Core.lexOrd at hOrd; rw [hGt] at hOrd; exact hOrd rfl
      have ⟨hNotR0, hNdR0⟩ := dedupGo_nodup r0 rest hS_rest hR0Key
      have hNotPrevTail : prev ∉ (dedupFirstByKeyGo Prod.fst r0 rest).map Prod.fst := fun hIn => by
        rcases List.mem_map.mp hIn with ⟨z, hzMem, hzKey⟩
        exact rid_ne_of_sandwich hR0NeP (hLe (r0, p0) List.mem_cons_self)
          (hR0Key z (mem_dedupGo Prod.fst r0 rest hzMem)) hzKey
      exact ⟨⟨Ne.symm hR0NeP, hNotPrevTail⟩, ⟨hNotR0, hNdR0⟩⟩

theorem dedupFirstByKey_nodup (xs : List (RecordId × Nat)) (hS : isSortedBy cmpOcc xs = true) :
    ((Core.dedupFirstByKey Prod.fst xs).map Prod.fst).Nodup := by
  cases xs with
  | nil => simp [Core.dedupFirstByKey]
  | cons hd rest =>
    rcases hd with ⟨r0, p0⟩
    have hR0Le := isSortedBy_mem_le cmpOcc cmpOcc_le_trans hS
    have hR0Key : ∀ z ∈ rest, cmpCharList r0.chars z.1.chars ≠ .gt := fun z hz hGt => by
      have hOrd := hR0Le z hz; unfold cmpOcc Core.lexOrd at hOrd; rw [hGt] at hOrd; exact hOrd rfl
    have ⟨hNotR0, hNdR0⟩ := dedupGo_nodup r0 rest (isSortedBy_tail cmpOcc (r0, p0) rest hS) hR0Key
    simpa [Core.dedupFirstByKey] using And.intro hNotR0 hNdR0

theorem filterMap_lookup_nodup (lookupFn : RecordId → Option VancouverRecord)
    (hId : ∀ rid r, lookupFn rid = some r → r.id = rid) :
    ∀ (ids : List RecordId), ids.Nodup → ((ids.filterMap lookupFn).map VancouverRecord.id).Nodup
  | [], _ => by simp
  | id0 :: rest, hINd => by
    simp only [List.nodup_cons] at hINd
    cases hL : lookupFn id0 with
    | none => simp [hL, filterMap_lookup_nodup lookupFn hId rest hINd.2]
    | some r0 =>
      have hId0 := hId id0 r0 hL
      simp only [List.filterMap_cons, hL, List.map_cons, List.nodup_cons]
      refine ⟨?_, filterMap_lookup_nodup lookupFn hId rest hINd.2⟩
      intro hMem
      rcases List.mem_map.mp hMem with ⟨r1, hr1, hr1Eq⟩
      rcases List.mem_filterMap.mp hr1 with ⟨id1, hid1, hid1L⟩
      rw [hId0, hId id1 r1 hid1L] at hr1Eq
      exact hINd.1 (hr1Eq ▸ hid1)

end CampCite.Vancouver.Proofs
