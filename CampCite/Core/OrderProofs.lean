import CampCite.Core.Ordering
import CampCite.Core.Document

namespace CampCite.Core

theorem cmpNat_asymm (a b : Nat) : cmpNat a b = .lt ↔ cmpNat b a = .gt := by
  rw [cmpNat_lt_iff, cmpNat_gt_iff]

theorem cmpNat_trans (a b c : Nat) :
    cmpNat a b = .lt → cmpNat b c = .lt → cmpNat a c = .lt := by
  rw [cmpNat_lt_iff, cmpNat_lt_iff, cmpNat_lt_iff]
  omega

theorem lexOrd_cmp_eq_iff {α : Type} (c1 : α → α → Ordering)
    (h1Eq : ∀ x y, c1 x y = .eq ↔ x = y)
    {a1 b1 : α} {o2 : Ordering} {P : Prop}
    (h2Eq : o2 = .eq ↔ P) :
    lexOrd (c1 a1 b1) o2 = .eq ↔ a1 = b1 ∧ P := by
  rw [lexOrd_eq_iff, h1Eq, h2Eq]

theorem lexOrd_cmp_asymm {α : Type} (c1 : α → α → Ordering)
    (h1Eq : ∀ x y, c1 x y = .eq ↔ x = y)
    (h1Asymm : ∀ x y, c1 x y = .lt ↔ c1 y x = .gt)
    {a1 b1 : α} {o2ab o2ba : Ordering}
    (h2Asymm : o2ab = .lt ↔ o2ba = .gt) :
    lexOrd (c1 a1 b1) o2ab = .lt ↔ lexOrd (c1 b1 a1) o2ba = .gt := by
  simp only [lexOrd_lt_iff, lexOrd_gt_iff, h1Asymm a1 b1, h1Eq, h2Asymm]
  exact ⟨fun h => h.elim Or.inl fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩,
         fun h => h.elim Or.inl fun ⟨e, t⟩ => Or.inr ⟨e.symm, t⟩⟩

theorem lexOrd_cmp_trans {α : Type} (c1 : α → α → Ordering)
    (h1Eq : ∀ x y, c1 x y = .eq ↔ x = y)
    (h1Trans : ∀ x y z, c1 x y = .lt → c1 y z = .lt → c1 x z = .lt)
    {a1 b1 d1 : α} {o2ab o2bd o2ad : Ordering}
    (h2Trans : o2ab = .lt → o2bd = .lt → o2ad = .lt) :
    lexOrd (c1 a1 b1) o2ab = .lt → lexOrd (c1 b1 d1) o2bd = .lt →
    lexOrd (c1 a1 d1) o2ad = .lt := by
  simp only [lexOrd_lt_iff, h1Eq]
  rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
  . exact Or.inl (h1Trans _ _ _ h1 h2)
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, h2Trans h1 h2⟩

theorem strict_lt_irrefl_of_refl {α : Type} (cmp : α → α → Ordering)
    (hRefl : ∀ x, cmp x x = .eq) (x : α) : cmp x x ≠ .lt := by
  rw [hRefl x]
  intro h; cases h

theorem strict_lt_irrefl_of_eq_iff {α : Type} (cmp : α → α → Ordering)
    (hEq : ∀ a b, cmp a b = .eq ↔ a = b) (x : α) : cmp x x ≠ .lt :=
  strict_lt_irrefl_of_refl cmp (fun a => (hEq a a).mpr rfl) x

theorem strict_trichotomy_of_ne_eq {o : Ordering} (hNe : o ≠ .eq) :
    o = .lt ∨ o = .gt := by
  cases o with
  | lt => exact Or.inl rfl
  | gt => exact Or.inr rfl
  | eq => exact False.elim (hNe rfl)

theorem recordCmp_eq_iff {ρ κ : Type} (cmpKey : κ → κ → Ordering)
    (hKeyEq : ∀ k1 k2, cmpKey k1 k2 = .eq ↔ k1 = k2)
    (keyOf : ρ → κ) (idOf : ρ → RecordId) (r1 r2 : ρ) :
    lexOrd (cmpKey (keyOf r1) (keyOf r2)) (cmpCharList (idOf r1).chars (idOf r2).chars) = .eq ↔
      keyOf r1 = keyOf r2 ∧ idOf r1 = idOf r2 := by
  rw [lexOrd_cmp_eq_iff cmpKey hKeyEq (cmpCharList_eq_iff (idOf r1).chars (idOf r2).chars)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, cleanText_eq_of_chars h2⟩,
         fun ⟨h1, h2⟩ => ⟨h1, congrArg CleanText.chars h2⟩⟩

theorem recordCmp_asymm {ρ κ : Type} (cmpKey : κ → κ → Ordering)
    (hKeyEq : ∀ k1 k2, cmpKey k1 k2 = .eq ↔ k1 = k2)
    (hKeyAsymm : ∀ k1 k2, cmpKey k1 k2 = .lt ↔ cmpKey k2 k1 = .gt)
    (keyOf : ρ → κ) (idOf : ρ → RecordId) (r1 r2 : ρ) :
    lexOrd (cmpKey (keyOf r1) (keyOf r2)) (cmpCharList (idOf r1).chars (idOf r2).chars) = .lt ↔
    lexOrd (cmpKey (keyOf r2) (keyOf r1)) (cmpCharList (idOf r2).chars (idOf r1).chars) = .gt :=
  lexOrd_cmp_asymm cmpKey hKeyEq hKeyAsymm (cmpCharList_asymm (idOf r1).chars (idOf r2).chars)

theorem recordCmp_lt_irrefl {ρ κ : Type} (cmpKey : κ → κ → Ordering)
    (hKeyEq : ∀ k1 k2, cmpKey k1 k2 = .eq ↔ k1 = k2)
    (keyOf : ρ → κ) (idOf : ρ → RecordId) (r : ρ) :
    lexOrd (cmpKey (keyOf r) (keyOf r)) (cmpCharList (idOf r).chars (idOf r).chars) ≠ .lt :=
  strict_lt_irrefl_of_refl
    (fun a b => lexOrd (cmpKey (keyOf a) (keyOf b)) (cmpCharList (idOf a).chars (idOf b).chars))
    (fun a => (recordCmp_eq_iff cmpKey hKeyEq keyOf idOf a a).mpr ⟨rfl, rfl⟩) r

theorem recordCmp_lt_trans {ρ κ : Type} (cmpKey : κ → κ → Ordering)
    (hKeyEq : ∀ k1 k2, cmpKey k1 k2 = .eq ↔ k1 = k2)
    (hKeyTrans : ∀ k1 k2 k3, cmpKey k1 k2 = .lt → cmpKey k2 k3 = .lt → cmpKey k1 k3 = .lt)
    (keyOf : ρ → κ) (idOf : ρ → RecordId) (r1 r2 r3 : ρ) :
    lexOrd (cmpKey (keyOf r1) (keyOf r2)) (cmpCharList (idOf r1).chars (idOf r2).chars) = .lt →
    lexOrd (cmpKey (keyOf r2) (keyOf r3)) (cmpCharList (idOf r2).chars (idOf r3).chars) = .lt →
    lexOrd (cmpKey (keyOf r1) (keyOf r3)) (cmpCharList (idOf r1).chars (idOf r3).chars) = .lt :=
  lexOrd_cmp_trans cmpKey hKeyEq hKeyTrans
    (cmpCharList_trans (idOf r1).chars (idOf r2).chars (idOf r3).chars)

theorem recordCmp_trichotomy {ρ κ : Type} (cmpKey : κ → κ → Ordering)
    (hKeyEq : ∀ k1 k2, cmpKey k1 k2 = .eq ↔ k1 = k2)
    (keyOf : ρ → κ) (idOf : ρ → RecordId) (r1 r2 : ρ) (hNe : idOf r1 ≠ idOf r2) :
    lexOrd (cmpKey (keyOf r1) (keyOf r2)) (cmpCharList (idOf r1).chars (idOf r2).chars) = .lt ∨
    lexOrd (cmpKey (keyOf r1) (keyOf r2)) (cmpCharList (idOf r1).chars (idOf r2).chars) = .gt :=
  strict_trichotomy_of_ne_eq fun h =>
    hNe ((recordCmp_eq_iff cmpKey hKeyEq keyOf idOf r1 r2).mp h).2

theorem cmpContributorSortKey_eq_iff (a b : ContributorSortKey) :
    cmpContributorSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨p1, s1, t1⟩; rcases b with ⟨p2, s2, t2⟩
  simp [cmpContributorSortKey, lexOrd_eq_iff, cmpCharList_eq_iff]

theorem cmpContributorSortKey_asymm (a b : ContributorSortKey) :
    cmpContributorSortKey a b = .lt ↔ cmpContributorSortKey b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
    (lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
      (cmpCharList_asymm a.tertiary b.tertiary))

theorem cmpContributorSortKey_trans (a b c : ContributorSortKey) :
    cmpContributorSortKey a b = .lt → cmpContributorSortKey b c = .lt →
    cmpContributorSortKey a c = .lt :=
  lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
    (lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
      (cmpCharList_trans a.tertiary b.tertiary c.tertiary))

theorem cmpContributorSortKeyList_eq_iff :
    ∀ xs ys : List ContributorSortKey, cmpContributorSortKeyList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpContributorSortKeyList]
  | [], _ :: _ => by simp [cmpContributorSortKeyList]
  | _ :: _, [] => by simp [cmpContributorSortKeyList]
  | x :: xs, y :: ys => by
    simp only [cmpContributorSortKeyList, lexOrd_eq_iff, cmpContributorSortKey_eq_iff,
      cmpContributorSortKeyList_eq_iff xs ys, List.cons.injEq]

theorem cmpContributorSortKeyList_asymm :
    ∀ xs ys : List ContributorSortKey,
      cmpContributorSortKeyList xs ys = .lt ↔ cmpContributorSortKeyList ys xs = .gt
  | [], [] => by simp [cmpContributorSortKeyList]
  | [], _ :: _ => by simp [cmpContributorSortKeyList]
  | _ :: _, [] => by simp [cmpContributorSortKeyList]
  | x :: xs, y :: ys =>
    lexOrd_cmp_asymm cmpContributorSortKey cmpContributorSortKey_eq_iff cmpContributorSortKey_asymm
      (cmpContributorSortKeyList_asymm xs ys)

theorem cmpContributorSortKeyList_trans :
    ∀ xs ys zs : List ContributorSortKey,
      cmpContributorSortKeyList xs ys = .lt → cmpContributorSortKeyList ys zs = .lt →
      cmpContributorSortKeyList xs zs = .lt
  | [], [], _ => by simp [cmpContributorSortKeyList]
  | [], _ :: _, [] => by simp [cmpContributorSortKeyList]
  | [], _ :: _, _ :: _ => by simp [cmpContributorSortKeyList]
  | _ :: _, [], _ => by simp [cmpContributorSortKeyList]
  | _ :: _, _ :: _, [] => by simp [cmpContributorSortKeyList]
  | x :: xs, y :: ys, z :: zs =>
    lexOrd_cmp_trans cmpContributorSortKey cmpContributorSortKey_eq_iff cmpContributorSortKey_trans
      (cmpContributorSortKeyList_trans xs ys zs)

theorem cmpNatTriple_eq_iff (a b : Nat × Nat × Nat) : cmpNatTriple a b = .eq ↔ a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp [cmpNatTriple, lexOrd_eq_iff, cmpNat_eq_iff]

theorem cmpNatTriple_asymm (a b : Nat × Nat × Nat) :
    cmpNatTriple a b = .lt ↔ cmpNatTriple b a = .gt :=
  lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
    (lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm (cmpNat_asymm a.2.2 b.2.2))

theorem cmpNatTriple_trans (a b c : Nat × Nat × Nat) :
    cmpNatTriple a b = .lt → cmpNatTriple b c = .lt → cmpNatTriple a c = .lt :=
  lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
    (lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans (cmpNat_trans a.2.2 b.2.2 c.2.2))

theorem cmpCharListPair_eq_iff (a b : List Char × List Char) :
    cmpCharListPair a b = .eq ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [cmpCharListPair, lexOrd_eq_iff, cmpCharList_eq_iff]

theorem cmpCharListPair_asymm (a b : List Char × List Char) :
    cmpCharListPair a b = .lt ↔ cmpCharListPair b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
    (cmpCharList_asymm a.2 b.2)

theorem cmpCharListPair_trans (a b c : List Char × List Char) :
    cmpCharListPair a b = .lt → cmpCharListPair b c = .lt → cmpCharListPair a c = .lt :=
  lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
    (cmpCharList_trans a.2 b.2 c.2)

theorem cmpCharListList_eq_iff :
    ∀ xs ys : List (List Char), cmpCharListList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpCharListList]
  | [], _ :: _ => by simp [cmpCharListList]
  | _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys => by
    simp only [cmpCharListList, lexOrd_eq_iff, cmpCharList_eq_iff,
      cmpCharListList_eq_iff xs ys, List.cons.injEq]

theorem cmpCharListList_asymm :
    ∀ xs ys : List (List Char), cmpCharListList xs ys = .lt ↔ cmpCharListList ys xs = .gt
  | [], [] => by simp [cmpCharListList]
  | [], _ :: _ => by simp [cmpCharListList]
  | _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys =>
    lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
      (cmpCharListList_asymm xs ys)

theorem cmpCharListList_trans :
    ∀ xs ys zs : List (List Char),
      cmpCharListList xs ys = .lt → cmpCharListList ys zs = .lt → cmpCharListList xs zs = .lt
  | [], [], _ => by simp [cmpCharListList]
  | [], _ :: _, [] => by simp [cmpCharListList]
  | [], _ :: _, _ :: _ => by simp [cmpCharListList]
  | _ :: _, [], _ => by simp [cmpCharListList]
  | _ :: _, _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys, z :: zs =>
    lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
      (cmpCharListList_trans xs ys zs)

end CampCite.Core
