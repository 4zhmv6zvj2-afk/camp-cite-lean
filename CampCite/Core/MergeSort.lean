namespace CampCite.Core

def isSortedBy {α : Type} (cmp : α → α → Ordering) : List α → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => (cmp r1 r2 != .gt) && isSortedBy cmp (r2 :: rest)

/-- Structurally recursive stable linear merge (zero `WellFounded.fix`, fast in kernel `rfl`). -/
def mergeByAux {α : Type} (cmp : α → α → Ordering) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    match cmp x y with
    | .gt => y :: mergeByAux cmp fuel (x :: xs) ys
    | _ => x :: mergeByAux cmp fuel xs (y :: ys)

def mergeBy {α : Type} (cmp : α → α → Ordering) (xs ys : List α) : List α :=
  mergeByAux cmp (xs.length + ys.length) xs ys

def mergePairs {α : Type} (cmp : α → α → Ordering) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeBy cmp xs ys :: mergePairs cmp rest

def mergeAllAux {α : Type} (cmp : α → α → Ordering) : Nat → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, xs :: rest => rest.foldl (mergeBy cmp) xs
  | fuel + 1, xss => mergeAllAux cmp fuel (mergePairs cmp xss)

/-- Total, stable O(N log N) bottom-up merge sort (zero `partial`, pure `Init`, kernel-reducible). -/
def mergeSort {α : Type} (cmp : α → α → Ordering) (xs : List α) : List α :=
  mergeAllAux cmp xs.length (xs.map fun x => [x])

private theorem mem_mergeByAux {α : Type} (cmp : α → α → Ordering) (z : α) :
    ∀ (fuel : Nat) (xs ys : List α), z ∈ mergeByAux cmp fuel xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, xs, ys => by simp [mergeByAux]
  | _ + 1, [], ys => by simp [mergeByAux]
  | _ + 1, x :: xs, [] => by simp [mergeByAux]
  | fuel + 1, x :: xs, y :: ys => by
    unfold mergeByAux
    cases cmp x y with
    | gt =>
      simp only [List.mem_cons, mem_mergeByAux cmp z fuel (x :: xs) ys]
      constructor
      . rintro (rfl | (rfl | hx) | hy)
        . exact Or.inr (Or.inl rfl)
        . exact Or.inl (Or.inl rfl)
        . exact Or.inl (Or.inr hx)
        . exact Or.inr (Or.inr hy)
      . rintro ((rfl | hx) | (rfl | hy))
        . exact Or.inr (Or.inl (Or.inl rfl))
        . exact Or.inr (Or.inl (Or.inr hx))
        . exact Or.inl rfl
        . exact Or.inr (Or.inr hy)
    | lt | eq =>
      simp only [List.mem_cons, mem_mergeByAux cmp z fuel xs (y :: ys)]
      constructor
      . rintro (rfl | hx | (rfl | hy))
        . exact Or.inl (Or.inl rfl)
        . exact Or.inl (Or.inr hx)
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr hy)
      . rintro ((rfl | hx) | (rfl | hy))
        . exact Or.inl rfl
        . exact Or.inr (Or.inl hx)
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inr (Or.inr hy))

theorem mem_mergeBy {α : Type} (cmp : α → α → Ordering) (z : α) (xs ys : List α) :
    z ∈ mergeBy cmp xs ys ↔ z ∈ xs ∨ z ∈ ys :=
  mem_mergeByAux cmp z (xs.length + ys.length) xs ys

private theorem mem_mergePairs {α : Type} (cmp : α → α → Ordering) (z : α) :
    ∀ xss : List (List α), (∃ l ∈ mergePairs cmp xss, z ∈ l) ↔ (∃ l ∈ xss, z ∈ l)
  | [] => by simp [mergePairs]
  | [xs] => by simp [mergePairs]
  | xs :: ys :: rest => by
    simp only [mergePairs, List.mem_cons, exists_eq_or_imp, mem_mergeBy,
      mem_mergePairs cmp z rest]
    exact ⟨fun h => match h with
      | .inl (.inl hx) => .inl hx
      | .inl (.inr hy) => .inr (.inl hy)
      | .inr hr => .inr (.inr hr),
     fun h => match h with
      | .inl hx => .inl (.inl hx)
      | .inr (.inl hy) => .inl (.inr hy)
      | .inr (.inr hr) => .inr hr⟩

private theorem mem_foldl_mergeBy {α : Type} (cmp : α → α → Ordering) (z : α)
    (rest : List (List α)) (acc : List α) :
    z ∈ rest.foldl (mergeBy cmp) acc ↔ z ∈ acc ∨ ∃ l ∈ rest, z ∈ l := by
  induction rest generalizing acc with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, ih, mem_mergeBy, List.mem_cons, exists_eq_or_imp]
    exact ⟨fun h => match h with
      | .inl (.inl ha) => .inl ha
      | .inl (.inr hl) => .inr (.inl hl)
      | .inr hls => .inr (.inr hls),
     fun h => match h with
      | .inl ha => .inl (.inl ha)
      | .inr (.inl hl) => .inl (.inr hl)
      | .inr (.inr hls) => .inr hls⟩

private theorem mem_mergeAllAux {α : Type} (cmp : α → α → Ordering) (z : α)
    (fuel : Nat) (xss : List (List α)) :
    z ∈ mergeAllAux cmp fuel xss ↔ ∃ l ∈ xss, z ∈ l := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [mergeAllAux]
    | cons xs rest =>
      cases rest with
      | nil => simp [mergeAllAux]
      | cons ys more =>
        simp only [mergeAllAux, mem_foldl_mergeBy, List.mem_cons, exists_eq_or_imp]
  | succ f ih =>
    cases xss with
    | nil => simp [mergeAllAux]
    | cons xs rest =>
      cases rest with
      | nil => simp [mergeAllAux]
      | cons ys more =>
        change z ∈ mergeAllAux cmp f (mergePairs cmp (xs :: ys :: more)) ↔ _
        rw [ih, mem_mergePairs]

theorem mem_mergeSort {α : Type} (cmp : α → α → Ordering) (z : α) (xs : List α) :
    z ∈ mergeSort cmp xs ↔ z ∈ xs := by
  unfold mergeSort
  rw [mem_mergeAllAux]
  constructor
  . rintro ⟨l, hl, hzl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨x, hx, rfl⟩
    rw [List.mem_singleton] at hzl
    subst hzl
    exact hx
  . intro hz
    exact ⟨[z], List.mem_map.mpr ⟨z, hz, rfl⟩, List.mem_singleton.mpr rfl⟩

private theorem isSortedBy_cons_of_head {α : Type} (cmp : α → α → Ordering)
    (x : α) (xs : List α)
    (hSorted : isSortedBy cmp xs = true)
    (hHead : ∀ y, xs.head? = some y → (cmp x y != .gt) = true) :
    isSortedBy cmp (x :: xs) = true := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [isSortedBy, Bool.and_eq_true]
    exact ⟨hHead y rfl, hSorted⟩

private theorem mergeByAux_head_le {α : Type} (cmp : α → α → Ordering)
    (z : α) (fuel : Nat) (xs ys : List α)
    (hx : ∀ a, xs.head? = some a → (cmp z a != .gt) = true)
    (hy : ∀ b, ys.head? = some b → (cmp z b != .gt) = true) :
    ∀ w, (mergeByAux cmp fuel xs ys).head? = some w → (cmp z w != .gt) = true := by
  cases fuel with
  | zero =>
    cases xs with
    | nil => simpa [mergeByAux] using hy
    | cons a as =>
      intro w hw; simp [mergeByAux] at hw; subst hw; exact hx a rfl
  | succ f =>
    cases xs with
    | nil => simpa [mergeByAux] using hy
    | cons a as =>
      cases ys with
      | nil => simpa [mergeByAux] using hx
      | cons b bs =>
        unfold mergeByAux
        cases cmp a b with
        | gt => intro w hw; simp at hw; subst hw; exact hy b rfl
        | lt | eq => intro w hw; simp at hw; subst hw; exact hx a rfl

private theorem mergeByAux_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt) :
    ∀ (fuel : Nat) (xs ys : List α),
      xs.length + ys.length <= fuel →
      isSortedBy cmp xs = true → isSortedBy cmp ys = true →
      isSortedBy cmp (mergeByAux cmp fuel xs ys) = true
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, hFuel, _, _ => by simp at hFuel
  | 0, _, _ :: _, hFuel, _, _ => by simp at hFuel
  | _ + 1, [], ys, _, _, hys => by simpa [mergeByAux] using hys
  | _ + 1, x :: xs, [], _, hxs, _ => by simpa [mergeByAux] using hxs
  | fuel + 1, x :: xs, y :: ys, hFuel, hxs, hys => by
    unfold mergeByAux
    cases hCmp : cmp x y with
    | gt =>
      have hyx : (cmp y x != .gt) = true := by
        have hlt : cmp y x = .lt := (hAsymm y x).mpr hCmp
        simp [hlt]
      have hysTail : isSortedBy cmp ys = true := by
        cases ys with
        | nil => rfl
        | cons y2 ys2 => exact (Bool.and_eq_true _ _ |>.mp hys).2
      have hFuel' : (x :: xs).length + ys.length <= fuel := by simp at hFuel ⊢; omega
      have hRec := mergeByAux_sorted cmp hAsymm fuel (x :: xs) ys hFuel' hxs hysTail
      apply isSortedBy_cons_of_head cmp y _ hRec
      apply mergeByAux_head_le cmp y fuel (x :: xs) ys
      . intro a ha; simp at ha; subst ha; exact hyx
      . intro b hb
        cases ys with
        | nil => simp at hb
        | cons y2 ys2 =>
          simp at hb; subst hb
          exact (Bool.and_eq_true _ _ |>.mp hys).1
    | lt | eq =>
      have hxy : (cmp x y != .gt) = true := by simp [hCmp]
      have hxsTail : isSortedBy cmp xs = true := by
        cases xs with
        | nil => rfl
        | cons x2 xs2 => exact (Bool.and_eq_true _ _ |>.mp hxs).2
      have hFuel' : xs.length + (y :: ys).length <= fuel := by simp at hFuel ⊢; omega
      have hRec := mergeByAux_sorted cmp hAsymm fuel xs (y :: ys) hFuel' hxsTail hys
      apply isSortedBy_cons_of_head cmp x _ hRec
      apply mergeByAux_head_le cmp x fuel xs (y :: ys)
      . intro a ha
        cases xs with
        | nil => simp at ha
        | cons x2 xs2 =>
          simp at ha; subst ha
          exact (Bool.and_eq_true _ _ |>.mp hxs).1
      . intro b hb; simp at hb; subst hb; exact hxy

theorem mergeBy_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt) (xs ys : List α)
    (hxs : isSortedBy cmp xs = true) (hys : isSortedBy cmp ys = true) :
    isSortedBy cmp (mergeBy cmp xs ys) = true :=
  mergeByAux_sorted cmp hAsymm (xs.length + ys.length) xs ys (Nat.le_refl _) hxs hys

private theorem mergePairs_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt) :
    ∀ xss : List (List α),
      (∀ l ∈ xss, isSortedBy cmp l = true) →
      (∀ l ∈ mergePairs cmp xss, isSortedBy cmp l = true)
  | [], _, _, h => by simp [mergePairs] at h
  | [xs], hall, l, h => by
    simp [mergePairs] at h; subst h; exact hall l (by simp)
  | xs :: ys :: rest, hall, l, h => by
    simp only [mergePairs, List.mem_cons] at h
    rcases h with rfl | hRest
    . exact mergeBy_sorted cmp hAsymm xs ys (hall xs (by simp)) (hall ys (by simp))
    . exact mergePairs_sorted cmp hAsymm rest
        (fun m hm => hall m (List.mem_cons_of_mem xs (List.mem_cons_of_mem ys hm))) l hRest

private theorem foldl_mergeBy_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (rest : List (List α)) (acc : List α)
    (hAcc : isSortedBy cmp acc = true)
    (hRest : ∀ l ∈ rest, isSortedBy cmp l = true) :
    isSortedBy cmp (rest.foldl (mergeBy cmp) acc) = true := by
  induction rest generalizing acc with
  | nil => exact hAcc
  | cons l ls ih =>
    exact ih (mergeBy cmp acc l)
      (mergeBy_sorted cmp hAsymm acc l hAcc (hRest l (by simp)))
      (fun m hm => hRest m (List.mem_cons_of_mem l hm))

private theorem mergeAllAux_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (fuel : Nat) (xss : List (List α))
    (hall : ∀ l ∈ xss, isSortedBy cmp l = true) :
    isSortedBy cmp (mergeAllAux cmp fuel xss) = true := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => rfl
    | cons xs rest =>
      cases rest with
      | nil => exact hall xs (by simp)
      | cons ys more =>
        exact foldl_mergeBy_sorted cmp hAsymm (ys :: more) xs
          (hall xs (by simp))
          (fun m hm => hall m (List.mem_cons_of_mem xs hm))
  | succ f ih =>
    cases xss with
    | nil => rfl
    | cons xs rest =>
      cases rest with
      | nil => exact hall xs (by simp)
      | cons ys more =>
        exact ih (mergePairs cmp (xs :: ys :: more))
          (mergePairs_sorted cmp hAsymm (xs :: ys :: more) hall)

theorem mergeSort_sorted {α : Type} (cmp : α → α → Ordering)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt) (xs : List α) :
    isSortedBy cmp (mergeSort cmp xs) = true := by
  unfold mergeSort
  apply mergeAllAux_sorted cmp hAsymm
  intro l hl
  simp only [List.mem_map] at hl
  rcases hl with ⟨x, _, rfl⟩
  rfl

private theorem mergeByAux_perm {α : Type} (cmp : α → α → Ordering) :
    ∀ (fuel : Nat) (xs ys : List α), List.Perm (mergeByAux cmp fuel xs ys) (xs ++ ys)
  | 0, xs, ys => by simp [mergeByAux]
  | _ + 1, [], ys => by simp [mergeByAux]
  | _ + 1, x :: xs, [] => by simp [mergeByAux]
  | fuel + 1, x :: xs, y :: ys => by
    unfold mergeByAux
    cases cmp x y with
    | gt =>
      have ih := mergeByAux_perm cmp fuel (x :: xs) ys
      exact (ih.cons y).trans (by
        have hmid : List.Perm (y :: (x :: xs ++ ys)) ((x :: xs) ++ y :: ys) := by
          simpa [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm
        exact hmid)
    | lt | eq =>
      have ih := mergeByAux_perm cmp fuel xs (y :: ys)
      exact ih.cons x

theorem mergeBy_perm {α : Type} (cmp : α → α → Ordering) (xs ys : List α) :
    List.Perm (mergeBy cmp xs ys) (xs ++ ys) :=
  mergeByAux_perm cmp (xs.length + ys.length) xs ys

private theorem mergePairs_perm {α : Type} (cmp : α → α → Ordering) :
    ∀ xss : List (List α), List.Perm (mergePairs cmp xss).flatten xss.flatten
  | [] => by simp [mergePairs]
  | [xs] => by simp [mergePairs]
  | xs :: ys :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeBy_perm cmp xs ys).append (mergePairs_perm cmp rest)

private theorem foldl_mergeBy_perm {α : Type} (cmp : α → α → Ordering)
    (rest : List (List α)) (acc : List α) :
    List.Perm (rest.foldl (mergeBy cmp) acc) (acc ++ rest.flatten) := by
  induction rest generalizing acc with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact (ih (mergeBy cmp acc l)).trans ((mergeBy_perm cmp acc l).append_right ls.flatten)

private theorem mergeAllAux_perm {α : Type} (cmp : α → α → Ordering)
    (fuel : Nat) (xss : List (List α)) :
    List.Perm (mergeAllAux cmp fuel xss) xss.flatten := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [mergeAllAux]
    | cons xs rest =>
      cases rest with
      | nil => simp [mergeAllAux]
      | cons ys more =>
        simpa [mergeAllAux, List.flatten_cons] using foldl_mergeBy_perm cmp (ys :: more) xs
  | succ f ih =>
    cases xss with
    | nil => simp [mergeAllAux]
    | cons xs rest =>
      cases rest with
      | nil => simp [mergeAllAux]
      | cons ys more =>
        exact (ih (mergePairs cmp (xs :: ys :: more))).trans (mergePairs_perm cmp (xs :: ys :: more))

private theorem flatten_map_singleton_eq {α : Type} :
    ∀ xs : List α, (xs.map fun x => [x]).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton_eq xs]

theorem mergeSort_perm {α : Type} (cmp : α → α → Ordering) (xs : List α) :
    List.Perm (mergeSort cmp xs) xs := by
  unfold mergeSort
  have h := mergeAllAux_perm cmp xs.length (xs.map fun x => [x])
  rwa [flatten_map_singleton_eq] at h

theorem length_mergeSort {α : Type} (cmp : α → α → Ordering) (xs : List α) :
    (mergeSort cmp xs).length = xs.length :=
  (mergeSort_perm cmp xs).length_eq

theorem nodup_mergeSort {α : Type} (cmp : α → α → Ordering) {xs : List α}
    (h : xs.Nodup) : (mergeSort cmp xs).Nodup :=
  (mergeSort_perm cmp xs).nodup_iff.mpr h

/-- Height-balanced AVL set for O(log N) dynamic membership tracking. -/
inductive KeySet (α : Type) where
  | empty
  | node (h : Nat) (left : KeySet α) (val : α) (right : KeySet α)

namespace KeySet

def height {α : Type} : KeySet α → Nat
  | .empty => 0
  | .node h _ _ _ => h

private def mk {α : Type} (l : KeySet α) (v : α) (r : KeySet α) : KeySet α :=
  .node (max l.height r.height + 1) l v r

private def balance {α : Type} (l : KeySet α) (v : α) (r : KeySet α) : KeySet α :=
  if l.height > r.height + 1 then
    match l with
    | .node _ ll lv lr =>
      if ll.height >= lr.height then mk ll lv (mk lr v r)
      else match lr with
        | .node _ lrl lrv lrr => mk (mk ll lv lrl) lrv (mk lrr v r)
        | .empty => mk l v r
    | .empty => mk l v r
  else if r.height > l.height + 1 then
    match r with
    | .node _ rl rv rr =>
      if rr.height >= rl.height then mk (mk l v rl) rv rr
      else match rl with
        | .node _ rll rlv rlr => mk (mk l v rll) rlv (mk rlr rv rr)
        | .empty => mk l v r
    | .empty => mk l v r
  else mk l v r

def contains {α : Type} (cmp : α → α → Ordering) (x : α) : KeySet α → Bool
  | .empty => false
  | .node _ l v r =>
    match cmp x v with
    | .eq => true
    | .lt => contains cmp x l
    | .gt => contains cmp x r

def insert {α : Type} (cmp : α → α → Ordering) (x : α) : KeySet α → KeySet α
  | .empty => .node 1 .empty x .empty
  | .node h l v r =>
    match cmp x v with
    | .eq => .node h l v r
    | .lt => balance (insert cmp x l) v r
    | .gt => balance l v (insert cmp x r)

end KeySet

end CampCite.Core
