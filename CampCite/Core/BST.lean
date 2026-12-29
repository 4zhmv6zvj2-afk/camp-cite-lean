import CampCite.Core.MergeSort
import CampCite.Core.Ordering

namespace CampCite.Core

/-- Pure algebraic balanced BST for O(log N) lookups in both compiled runtime and kernel `rfl`. -/
inductive BST (α : Type) where
  | leaf
  | node (left : BST α) (val : α) (right : BST α)

def BST.toList {α : Type} : BST α → List α
  | .leaf => []
  | .node l v r => l.toList ++ v :: r.toList

def takeBSTAux {α : Type} : Nat → Nat → List α → BST α × List α
  | 0, _, xs => (.leaf, xs)
  | _, 0, xs => (.leaf, xs)
  | fuel + 1, n, xs =>
    let leftN := (n - 1) / 2
    let rightN := n - 1 - leftN
    let (l, rem1) := takeBSTAux fuel leftN xs
    match rem1 with
    | [] => (l, [])
    | v :: rem2 =>
      let (r, rem3) := takeBSTAux fuel rightN rem2
      (.node l v r, rem3)

def log2BoundAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n => if n <= 1 then 1 else 1 + log2BoundAux fuel (n / 2)

/-- Build a balanced BST from a sorted list in O(N) time (structural recursion on tree height). -/
def bstOfSorted {α : Type} (xs : List α) : BST α :=
  let n := xs.length
  let depth := log2BoundAux (n + 1) n + 1
  (takeBSTAux depth n xs).1

/-- O(log N) lookup in a balanced BST (structurally recursive on `BST α`). -/
def bstFind {α κ : Type} (cmpKey : κ → α → Ordering) (target : κ) : BST α → Option α
  | .leaf => none
  | .node l v r =>
    match cmpKey target v with
    | .eq => some v
    | .lt => bstFind cmpKey target l
    | .gt => bstFind cmpKey target r

theorem lt_two_pow_log2BoundAux :
    ∀ (fuel n : Nat), n < fuel → n < 2 ^ log2BoundAux fuel n
  | 0, _, h => by omega
  | _ + 1, 0, _ => by simp [log2BoundAux]
  | fuel + 1, n + 1, h => by
    have hEq : log2BoundAux (fuel + 1) (n + 1) =
        if n + 1 <= 1 then 1 else 1 + log2BoundAux fuel ((n + 1) / 2) := rfl
    rw [hEq]
    by_cases h1 : n + 1 <= 1
    . simp only [h1, ↓reduceIte]
      omega
    . simp only [h1, ↓reduceIte]
      have hHalf : (n + 1) / 2 < fuel := by omega
      have ih := lt_two_pow_log2BoundAux fuel ((n + 1) / 2) hHalf
      rw [Nat.add_comm 1 _, Nat.pow_succ]
      omega

theorem bstOfSorted_depth_sufficient (n : Nat) :
    n < 2 ^ (log2BoundAux (n + 1) n + 1) := by
  have h := lt_two_pow_log2BoundAux (n + 1) n (by omega)
  rw [Nat.pow_succ]
  omega

theorem takeBSTAux_spec {α : Type} :
    ∀ (fuel n : Nat) (xs : List α),
      n ≤ xs.length →
      n < 2 ^ fuel →
      (takeBSTAux fuel n xs).1.toList = xs.take n ∧ (takeBSTAux fuel n xs).2 = xs.drop n
  | 0, n, xs, _, hPow => by
    have hn : n = 0 := by simp at hPow; omega
    subst hn
    simp [takeBSTAux, BST.toList]
  | _ + 1, 0, xs, _, _ => by
    simp [takeBSTAux, BST.toList]
  | fuel + 1, n + 1, xs, hLen, hPow => by
    let leftN := n / 2
    let rightN := n - leftN
    have hStep : takeBSTAux (fuel + 1) (n + 1) xs =
        (let (l, rem1) := takeBSTAux fuel leftN xs
         match rem1 with
         | [] => (l, [])
         | v :: rem2 =>
           let (r, rem3) := takeBSTAux fuel rightN rem2
           (.node l v r, rem3)) := by
      simp [takeBSTAux, leftN, rightN]
    have hPowF : n + 1 < 2 * 2 ^ fuel := by
      rw [Nat.pow_succ] at hPow; omega
    have hLeftPow : leftN < 2 ^ fuel := by omega
    have hRightPow : rightN < 2 ^ fuel := by omega
    have hLeftLen : leftN ≤ xs.length := by omega
    have hLeft := takeBSTAux_spec fuel leftN xs hLeftLen hLeftPow
    rw [hStep]
    rcases hL : takeBSTAux fuel leftN xs with ⟨l, rem1⟩
    rw [hL] at hLeft
    dsimp only at hLeft ⊢
    have hDropNe : xs.drop leftN ≠ [] := by
      intro hNil
      have := congrArg List.length hNil
      simp at this
      omega
    cases hRem : xs.drop leftN with
    | nil => exact False.elim (hDropNe hRem)
    | cons v rem2 =>
      rw [hRem] at hLeft
      rcases hLeft with ⟨hlList, rfl⟩
      have hRemLen : rem2.length = xs.length - (leftN + 1) := by
        have := congrArg List.length hRem
        simp at this
        omega
      have hRightLen : rightN ≤ rem2.length := by omega
      have hRight := takeBSTAux_spec fuel rightN rem2 hRightLen hRightPow
      rcases hR : takeBSTAux fuel rightN rem2 with ⟨r, rem3⟩
      dsimp only [BST.toList]
      rw [hR] at hRight ⊢
      dsimp only [BST.toList] at hRight ⊢
      rcases hRight with ⟨hrList, hrDrop⟩
      rw [hlList, hrList, hrDrop]
      have hTake : xs.take (n + 1) = xs.take leftN ++ (xs.drop leftN).take (rightN + 1) := by
        have hSum : n + 1 = leftN + (rightN + 1) := by omega
        rw [hSum, List.take_add]
      have hDrop : xs.drop (n + 1) = (xs.drop leftN).drop (rightN + 1) := by
        have hSum : n + 1 = leftN + (rightN + 1) := by omega
        rw [hSum, ← List.drop_drop]
      rw [hTake, hDrop, hRem]
      simp

theorem bstOfSorted_toList {α : Type} (xs : List α) :
    (bstOfSorted xs).toList = xs := by
  unfold bstOfSorted
  have h := (takeBSTAux_spec (log2BoundAux (xs.length + 1) xs.length + 1) xs.length xs
    (Nat.le_refl _) (bstOfSorted_depth_sufficient xs.length)).1
  simpa using h

def bstAll {α : Type} (p : α → Prop) : BST α → Prop
  | .leaf => True
  | .node l v r => bstAll p l ∧ p v ∧ bstAll p r

theorem bstAll_iff_mem {α : Type} (p : α → Prop) :
    ∀ t : BST α, bstAll p t ↔ ∀ x ∈ t.toList, p x
  | .leaf => by simp [bstAll, BST.toList]
  | .node l v r => by
    simp [bstAll, BST.toList, bstAll_iff_mem p l, bstAll_iff_mem p r]
    constructor
    . rintro ⟨hl, hv, hr⟩ x (hx | rfl | hx)
      . exact hl x hx
      . exact hv
      . exact hr x hx
    . intro h
      exact ⟨fun x hx => h x (Or.inl hx), h v (Or.inr (Or.inl rfl)),
        fun x hx => h x (Or.inr (Or.inr hx))⟩

def isBST {α : Type} (cmp : α → α → Ordering) : BST α → Prop
  | .leaf => True
  | .node l v r =>
    isBST cmp l ∧ isBST cmp r ∧
    bstAll (fun a => cmp a v ≠ .gt) l ∧
    bstAll (fun b => cmp v b ≠ .gt) r

private theorem isSortedBy_split {α : Type} (cmp : α → α → Ordering)
    (hTransLe : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt)
    (xs ys : List α) (h : isSortedBy cmp (xs ++ ys) = true) :
    isSortedBy cmp xs = true ∧ isSortedBy cmp ys = true ∧
    (∀ a ∈ xs, ∀ b ∈ ys, cmp a b ≠ .gt) := by
  induction xs with
  | nil =>
    exact ⟨rfl, by simpa using h, fun _ ha => by simp at ha⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact ⟨rfl, rfl, fun _ _ _ hb => by simp at hb⟩
      | cons y ys' =>
        simp only [List.singleton_append, isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        refine ⟨rfl, h.2, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at ha; subst ha
        rcases List.mem_cons.mp hb with rfl | hb'
        . exact h.1
        . have hAll : ∀ w ws, isSortedBy cmp (w :: ws) = true → ∀ z ∈ ws, cmp w z ≠ .gt := by
            intro w ws
            induction ws generalizing w with
            | nil => intro _ _ hz; simp at hz
            | cons w2 ws2 ihw =>
              intro hw z hz
              simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
              rcases List.mem_cons.mp hz with rfl | hz'
              . exact hw.1
              . exact hTransLe w w2 z hw.1 (ihw w2 hw.2 z hz')
          exact hTransLe a y b h.1 (hAll y ys' h.2 b hb')
    | cons x2 xs' =>
      simp only [List.cons_append, isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hTail := ih h.2
      refine ⟨by simp [isSortedBy, h.1, hTail.1], hTail.2.1, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha'
      . exact hTransLe a x2 b h.1 (hTail.2.2 x2 List.mem_cons_self b hb)
      . exact hTail.2.2 a ha' b hb

theorem isBST_of_isSortedBy_toList {α : Type} (cmp : α → α → Ordering)
    (hTransLe : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt) :
    ∀ t : BST α, isSortedBy cmp t.toList = true → isBST cmp t
  | .leaf, _ => trivial
  | .node l v r, h => by
    have ⟨hl, hvr, hAll⟩ := isSortedBy_split cmp hTransLe l.toList (v :: r.toList) h
    have ⟨_, hr, hRightAll⟩ := isSortedBy_split cmp hTransLe [v] r.toList hvr
    refine ⟨isBST_of_isSortedBy_toList cmp hTransLe l hl,
      isBST_of_isSortedBy_toList cmp hTransLe r hr, ?_, ?_⟩
    . exact (bstAll_iff_mem _ l).mpr fun a ha => hAll a ha v (by simp)
    . exact (bstAll_iff_mem _ r).mpr fun b hb => hRightAll v (by simp) b hb

theorem bstFind_sound {α κ : Type} (cmpKey : κ → α → Ordering) (k : κ) :
    ∀ (t : BST α) (v : α), bstFind cmpKey k t = some v → v ∈ t.toList ∧ cmpKey k v = .eq
  | .leaf, _, h => by simp [bstFind] at h
  | .node l v0 r, v, h => by
    unfold bstFind at h
    cases hc : cmpKey k v0 with
    | eq =>
      simp only [hc, Option.some.injEq] at h
      subst h
      exact ⟨by simp [BST.toList], hc⟩
    | lt =>
      simp only [hc] at h
      have ⟨hm, heq⟩ := bstFind_sound cmpKey k l v h
      exact ⟨by simp [BST.toList, hm], heq⟩
    | gt =>
      simp only [hc] at h
      have ⟨hm, heq⟩ := bstFind_sound cmpKey k r v h
      exact ⟨by simp [BST.toList, hm], heq⟩

theorem bstFind_complete {α κ : Type} (cmp : α → α → Ordering) (cmpKey : κ → α → Ordering)
    (hLeft : ∀ k a b, cmpKey k a = .lt → cmp a b ≠ .gt → cmpKey k b = .lt)
    (hRight : ∀ k a b, cmpKey k b = .gt → cmp a b ≠ .gt → cmpKey k a = .gt)
    (k : κ) :
    ∀ (t : BST α) (v : α),
      isBST cmp t → v ∈ t.toList → cmpKey k v = .eq →
      ∃ w, bstFind cmpKey k t = some w ∧ w ∈ t.toList ∧ cmpKey k w = .eq
  | .leaf, _, _, hm, _ => by simp [BST.toList] at hm
  | .node l v0 r, v, hbst, hm, heq => by
    rcases hbst with ⟨hlBst, hrBst, hlAll, hrAll⟩
    unfold bstFind
    cases hc : cmpKey k v0 with
    | eq => exact ⟨v0, rfl, by simp [BST.toList], hc⟩
    | lt =>
      simp only [BST.toList, List.mem_append, List.mem_cons] at hm
      rcases hm with hml | rfl | hmr
      . obtain ⟨w, hw, hwm, hweq⟩ := bstFind_complete cmp cmpKey hLeft hRight k l v hlBst hml heq
        exact ⟨w, hw, by simp [BST.toList, hwm], hweq⟩
      . rw [hc] at heq; cases heq
      . have hle := (bstAll_iff_mem _ r).mp hrAll v hmr
        have hlt := hLeft k v0 v hc hle
        rw [hlt] at heq; cases heq
    | gt =>
      simp only [BST.toList, List.mem_append, List.mem_cons] at hm
      rcases hm with hml | rfl | hmr
      . have hle := (bstAll_iff_mem _ l).mp hlAll v hml
        have hgt := hRight k v v0 hc hle
        rw [hgt] at heq; cases heq
      . rw [hc] at heq; cases heq
      . obtain ⟨w, hw, hwm, hweq⟩ := bstFind_complete cmp cmpKey hLeft hRight k r v hrBst hmr heq
        exact ⟨w, hw, by simp [BST.toList, hwm], hweq⟩

theorem bstFind_ofSorted_sound {α κ : Type} (cmpKey : κ → α → Ordering) (xs : List α)
    (k : κ) (v : α) (h : bstFind cmpKey k (bstOfSorted xs) = some v) :
    v ∈ xs ∧ cmpKey k v = .eq := by
  have ⟨hm, heq⟩ := bstFind_sound cmpKey k (bstOfSorted xs) v h
  rw [bstOfSorted_toList] at hm
  exact ⟨hm, heq⟩

theorem bstFind_ofSorted_complete {α κ : Type} (cmp : α → α → Ordering)
    (cmpKey : κ → α → Ordering)
    (hTransLe : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt)
    (hLeft : ∀ k a b, cmpKey k a = .lt → cmp a b ≠ .gt → cmpKey k b = .lt)
    (hRight : ∀ k a b, cmpKey k b = .gt → cmp a b ≠ .gt → cmpKey k a = .gt)
    (xs : List α) (hSorted : isSortedBy cmp xs = true)
    (k : κ) (v : α) (hm : v ∈ xs) (heq : cmpKey k v = .eq) :
    ∃ w, bstFind cmpKey k (bstOfSorted xs) = some w ∧ w ∈ xs ∧ cmpKey k w = .eq := by
  have hBst : isBST cmp (bstOfSorted xs) :=
    isBST_of_isSortedBy_toList cmp hTransLe (bstOfSorted xs) (by rw [bstOfSorted_toList]; exact hSorted)
  have hm' : v ∈ (bstOfSorted xs).toList := by rw [bstOfSorted_toList]; exact hm
  obtain ⟨w, hw, hwm, hweq⟩ := bstFind_complete cmp cmpKey hLeft hRight k (bstOfSorted xs) v hBst hm' heq
  rw [bstOfSorted_toList] at hwm
  exact ⟨w, hw, hwm, hweq⟩

theorem bstFind_ofSorted_unique {α κ : Type} (cmp : α → α → Ordering)
    (cmpKey : κ → α → Ordering)
    (hTransLe : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt)
    (hLeft : ∀ k a b, cmpKey k a = .lt → cmp a b ≠ .gt → cmpKey k b = .lt)
    (hRight : ∀ k a b, cmpKey k b = .gt → cmp a b ≠ .gt → cmpKey k a = .gt)
    (xs : List α) (hSorted : isSortedBy cmp xs = true)
    (k : κ) (v : α) (hm : v ∈ xs) (heq : cmpKey k v = .eq)
    (hUniq : ∀ w ∈ xs, cmpKey k w = .eq → w = v) :
    bstFind cmpKey k (bstOfSorted xs) = some v := by
  obtain ⟨w, hw, hwm, hweq⟩ :=
    bstFind_ofSorted_complete cmp cmpKey hTransLe hLeft hRight xs hSorted k v hm heq
  rw [hUniq w hwm hweq] at hw
  exact hw

theorem isSortedBy_of_lex_fst {α : Type} (c1 c2 : α → α → Ordering)
    (xs : List α) (h : isSortedBy (fun a b => lexOrd (c1 a b) (c2 a b)) xs = true) :
    isSortedBy c1 xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
      refine ⟨?_, ih h.2⟩
      intro hgt
      apply h.1
      simp [hgt, lexOrd]

theorem bstFind_ofSorted_key_some {α κ : Type} (c : κ → κ → Ordering) (keyOf : α → κ)
    (hEq : ∀ a b, c a b = .eq ↔ a = b)
    (hAsymm : ∀ a b, c a b = .lt ↔ c b a = .gt)
    (hTrans : ∀ a b d, c a b = .lt → c b d = .lt → c a d = .lt)
    (xs : List α) (hSorted : isSortedBy (fun a b => c (keyOf a) (keyOf b)) xs = true)
    (v : α) (hm : v ∈ xs) (hUniq : ∀ w ∈ xs, keyOf w = keyOf v → w = v) :
    bstFind (fun k a => c k (keyOf a)) (keyOf v) (bstOfSorted xs) = some v :=
  bstFind_ofSorted_unique (fun a b => c (keyOf a) (keyOf b)) (fun k a => c k (keyOf a))
    (fun _ _ _ => le_trans_of_strict c hEq hTrans)
    (fun _ _ _ => lt_of_lt_of_le_strict c hEq hTrans)
    (fun _ _ _ => gt_of_gt_of_le_strict c hEq hAsymm hTrans)
    xs hSorted (keyOf v) v hm ((hEq _ _).mpr rfl)
    (fun w hwm heq => hUniq w hwm ((hEq _ _).mp heq).symm)

theorem bstFind_ofSorted_key_none {α κ : Type} (c : κ → κ → Ordering) (keyOf : α → κ)
    (hEq : ∀ a b, c a b = .eq ↔ a = b)
    (xs : List α) (k : κ) (hMiss : ∀ v ∈ xs, keyOf v ≠ k) :
    bstFind (fun k a => c k (keyOf a)) k (bstOfSorted xs) = none := by
  cases h : bstFind (fun k a => c k (keyOf a)) k (bstOfSorted xs) with
  | none => rfl
  | some v =>
    have ⟨hm, heq⟩ := bstFind_ofSorted_sound (fun k a => c k (keyOf a)) xs k v h
    exact False.elim (hMiss v hm ((hEq k (keyOf v)).mp heq).symm)

end CampCite.Core