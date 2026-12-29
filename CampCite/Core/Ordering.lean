import CampCite.Core.CleanText
import CampCite.Core.Contributor

namespace CampCite.Core

def lexOrd (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | o => o

def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

def cmpNatTriple (a b : Nat × Nat × Nat) : Ordering :=
  lexOrd (cmpNat a.1 b.1) (lexOrd (cmpNat a.2.1 b.2.1) (cmpNat a.2.2 b.2.2))

def cmpChar (a b : Char) : Ordering :=
  cmpNat a.toNat b.toNat

def cmpCharList : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c1 :: cs1, c2 :: cs2 => lexOrd (cmpChar c1 c2) (cmpCharList cs1 cs2)

def cmpCharListList : List (List Char) → List (List Char) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s1 :: ss1, s2 :: ss2 => lexOrd (cmpCharList s1 s2) (cmpCharListList ss1 ss2)

def cmpCharListPair (a b : List Char × List Char) : Ordering :=
  lexOrd (cmpCharList a.1 b.1) (cmpCharList a.2 b.2)

def cmpOptChar : Option Char → Option Char → Ordering
  | none, none => .eq
  | some _, none => .lt
  | none, some _ => .gt
  | some a, some b => cmpChar a b

def cmpOptNat : Option Nat → Option Nat → Ordering
  | some a, some b => cmpNat a b
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq

def cmpContributorSortKey (a b : ContributorSortKey) : Ordering :=
  lexOrd (cmpCharList a.primary b.primary)
    (lexOrd (cmpCharList a.secondary b.secondary) (cmpCharList a.tertiary b.tertiary))

def cmpContributorSortKeyList : List ContributorSortKey → List ContributorSortKey → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | k1 :: ks1, k2 :: ks2 =>
    lexOrd (cmpContributorSortKey k1 k2) (cmpContributorSortKeyList ks1 ks2)

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]; omega
  . by_cases h2 : a > b
    . simp [h1, h2]; omega
    . simp [h1, h2]; omega

theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]
  . by_cases h2 : a > b
    . simp [h1, h2]
    . simp [h1, h2]

theorem cmpNat_gt_iff (a b : Nat) : cmpNat a b = .gt ↔ b < a := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]; omega
  . by_cases h2 : a > b
    . simp [h1, h2]
    . simp [h1, h2]

theorem cmpChar_eq_iff (a b : Char) : cmpChar a b = .eq ↔ a = b := by
  rw [cmpChar, cmpNat_eq_iff]
  constructor
  . intro h
    cases a with
    | mk va ha =>
      cases b with
      | mk vb hb =>
        have hv : va = vb := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
        subst hv
        rfl
  . intro h; rw [h]

theorem cmpChar_asymm (a b : Char) : cmpChar a b = .lt ↔ cmpChar b a = .gt := by
  rw [cmpChar, cmpChar, cmpNat_lt_iff, cmpNat_gt_iff]

theorem cmpChar_trans (a b c : Char) :
    cmpChar a b = .lt → cmpChar b c = .lt → cmpChar a c = .lt := by
  rw [cmpChar, cmpChar, cmpChar, cmpNat_lt_iff, cmpNat_lt_iff, cmpNat_lt_iff]
  omega

theorem lexOrd_eq_iff (o1 o2 : Ordering) : lexOrd o1 o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
  cases o1 <;> simp [lexOrd]

theorem lexOrd_lt_iff (o1 o2 : Ordering) :
    lexOrd o1 o2 = .lt ↔ o1 = .lt ∨ (o1 = .eq ∧ o2 = .lt) := by
  cases o1 <;> simp [lexOrd]

theorem lexOrd_gt_iff (o1 o2 : Ordering) :
    lexOrd o1 o2 = .gt ↔ o1 = .gt ∨ (o1 = .eq ∧ o2 = .gt) := by
  cases o1 <;> simp [lexOrd]

theorem cmpCharList_eq_iff : ∀ xs ys : List Char, cmpCharList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpCharList]
  | [], _ :: _ => by simp [cmpCharList]
  | _ :: _, [] => by simp [cmpCharList]
  | x :: xs, y :: ys => by
    simp only [cmpCharList, lexOrd_eq_iff, cmpChar_eq_iff, cmpCharList_eq_iff xs ys, List.cons.injEq]

theorem cmpCharList_asymm :
    ∀ xs ys : List Char, cmpCharList xs ys = .lt ↔ cmpCharList ys xs = .gt
  | [], [] => by simp [cmpCharList]
  | [], _ :: _ => by simp [cmpCharList]
  | _ :: _, [] => by simp [cmpCharList]
  | x :: xs, y :: ys => by
    simp only [cmpCharList, lexOrd_lt_iff, lexOrd_gt_iff, cmpChar_asymm x y,
      cmpChar_eq_iff, cmpCharList_asymm xs ys]
    constructor
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩

theorem cmpCharList_trans :
    ∀ xs ys zs : List Char, cmpCharList xs ys = .lt → cmpCharList ys zs = .lt → cmpCharList xs zs = .lt
  | [], [], _ => by simp [cmpCharList]
  | [], _ :: _, [] => by simp [cmpCharList]
  | [], _ :: _, _ :: _ => by simp [cmpCharList]
  | _ :: _, [], _ => by simp [cmpCharList]
  | _ :: _, _ :: _, [] => by simp [cmpCharList]
  | x :: xs, y :: ys, z :: zs => by
    simp only [cmpCharList, lexOrd_lt_iff, cmpChar_eq_iff]
    rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
    . exact Or.inl (cmpChar_trans x y z h1 h2)
    . exact Or.inl h1
    . exact Or.inl h2
    . exact Or.inr ⟨rfl, cmpCharList_trans xs ys zs h1 h2⟩

theorem cmpContributorSortKey_eq_iff (a b : ContributorSortKey) :
    cmpContributorSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨p1, s1, t1⟩; rcases b with ⟨p2, s2, t2⟩
  simp [cmpContributorSortKey, lexOrd_eq_iff, cmpCharList_eq_iff]

theorem cmpContributorSortKey_asymm (a b : ContributorSortKey) :
    cmpContributorSortKey a b = .lt ↔ cmpContributorSortKey b a = .gt := by
  rcases a with ⟨p1, s1, t1⟩; rcases b with ⟨p2, s2, t2⟩
  simp only [cmpContributorSortKey, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpCharList_asymm p1 p2, cmpCharList_eq_iff,
    cmpCharList_asymm s1 s2, cmpCharList_asymm t1 t2]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem cmpContributorSortKey_trans (a b c : ContributorSortKey) :
    cmpContributorSortKey a b = .lt → cmpContributorSortKey b c = .lt →
    cmpContributorSortKey a c = .lt := by
  rcases a with ⟨p1, s1, t1⟩; rcases b with ⟨p2, s2, t2⟩; rcases c with ⟨p3, s3, t3⟩
  simp only [cmpContributorSortKey, lexOrd_lt_iff, cmpCharList_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩)
  . exact Or.inl (cmpCharList_trans p1 p2 p3 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (cmpCharList_trans s1 s2 s3 h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, cmpCharList_trans t1 t2 t3 h1 h2⟩⟩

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
  | x :: xs, y :: ys => by
    simp only [cmpContributorSortKeyList, lexOrd_lt_iff, lexOrd_gt_iff,
      cmpContributorSortKey_asymm x y, cmpContributorSortKey_eq_iff,
      cmpContributorSortKeyList_asymm xs ys]
    constructor
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩

theorem cmpContributorSortKeyList_trans :
    ∀ xs ys zs : List ContributorSortKey,
      cmpContributorSortKeyList xs ys = .lt → cmpContributorSortKeyList ys zs = .lt →
      cmpContributorSortKeyList xs zs = .lt
  | [], [], _ => by simp [cmpContributorSortKeyList]
  | [], _ :: _, [] => by simp [cmpContributorSortKeyList]
  | [], _ :: _, _ :: _ => by simp [cmpContributorSortKeyList]
  | _ :: _, [], _ => by simp [cmpContributorSortKeyList]
  | _ :: _, _ :: _, [] => by simp [cmpContributorSortKeyList]
  | x :: xs, y :: ys, z :: zs => by
    simp only [cmpContributorSortKeyList, lexOrd_lt_iff, cmpContributorSortKey_eq_iff]
    rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
    . exact Or.inl (cmpContributorSortKey_trans x y z h1 h2)
    . exact Or.inl h1
    . exact Or.inl h2
    . exact Or.inr ⟨rfl, cmpContributorSortKeyList_trans xs ys zs h1 h2⟩

theorem cmpNatTriple_eq_iff (a b : Nat × Nat × Nat) : cmpNatTriple a b = .eq ↔ a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp [cmpNatTriple, lexOrd_eq_iff, cmpNat_eq_iff]

theorem cmpNatTriple_asymm (a b : Nat × Nat × Nat) :
    cmpNatTriple a b = .lt ↔ cmpNatTriple b a = .gt := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [cmpNatTriple, lexOrd_lt_iff, lexOrd_gt_iff, cmpNat_lt_iff, cmpNat_gt_iff, cmpNat_eq_iff]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem cmpNatTriple_trans (a b c : Nat × Nat × Nat) :
    cmpNatTriple a b = .lt → cmpNatTriple b c = .lt → cmpNatTriple a c = .lt := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp only [cmpNatTriple, lexOrd_lt_iff, cmpNat_lt_iff, cmpNat_eq_iff]
  omega

theorem cleanText_eq_of_chars {a b : CleanText} (h : a.chars = b.chars) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

theorem cmpOptChar_eq_iff (a b : Option Char) : cmpOptChar a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpOptChar, cmpChar_eq_iff]

theorem cmpOptChar_asymm (a b : Option Char) :
    cmpOptChar a b = .lt ↔ cmpOptChar b a = .gt := by
  cases a <;> cases b <;> simp [cmpOptChar, cmpChar_asymm]

theorem cmpOptChar_trans (a b c : Option Char) :
    cmpOptChar a b = .lt → cmpOptChar b c = .lt → cmpOptChar a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp [cmpOptChar]
  exact cmpChar_trans _ _ _

theorem cmpOptNat_eq_iff (a b : Option Nat) : cmpOptNat a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpOptNat, cmpNat_eq_iff]

theorem cmpOptNat_asymm (a b : Option Nat) :
    cmpOptNat a b = .lt ↔ cmpOptNat b a = .gt := by
  cases a <;> cases b <;> simp [cmpOptNat, cmpNat_lt_iff, cmpNat_gt_iff]

theorem cmpOptNat_trans (a b c : Option Nat) :
    cmpOptNat a b = .lt → cmpOptNat b c = .lt → cmpOptNat a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp [cmpOptNat, cmpNat_lt_iff]
  omega

theorem cmpCharListPair_eq_iff (a b : List Char × List Char) :
    cmpCharListPair a b = .eq ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [cmpCharListPair, lexOrd_eq_iff, cmpCharList_eq_iff]

theorem cmpCharListPair_asymm (a b : List Char × List Char) :
    cmpCharListPair a b = .lt ↔ cmpCharListPair b a = .gt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [cmpCharListPair, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpCharList_asymm a1 b1, cmpCharList_eq_iff, cmpCharList_asymm a2 b2]
  constructor
  . rintro (h | ⟨rfl, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, h⟩
  . rintro (h | ⟨rfl, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, h⟩

theorem cmpCharListPair_trans (a b c : List Char × List Char) :
    cmpCharListPair a b = .lt → cmpCharListPair b c = .lt → cmpCharListPair a c = .lt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp only [cmpCharListPair, lexOrd_lt_iff, cmpCharList_eq_iff]
  rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
  . exact Or.inl (cmpCharList_trans a1 b1 c1 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, cmpCharList_trans a2 b2 c2 h1 h2⟩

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
  | x :: xs, y :: ys => by
    simp only [cmpCharListList, lexOrd_lt_iff, lexOrd_gt_iff,
      cmpCharList_asymm x y, cmpCharList_eq_iff, cmpCharListList_asymm xs ys]
    constructor
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩

theorem cmpCharListList_trans :
    ∀ xs ys zs : List (List Char),
      cmpCharListList xs ys = .lt → cmpCharListList ys zs = .lt → cmpCharListList xs zs = .lt
  | [], [], _ => by simp [cmpCharListList]
  | [], _ :: _, [] => by simp [cmpCharListList]
  | [], _ :: _, _ :: _ => by simp [cmpCharListList]
  | _ :: _, [], _ => by simp [cmpCharListList]
  | _ :: _, _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys, z :: zs => by
    simp only [cmpCharListList, lexOrd_lt_iff, cmpCharList_eq_iff]
    rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
    . exact Or.inl (cmpCharList_trans x y z h1 h2)
    . exact Or.inl h1
    . exact Or.inl h2
    . exact Or.inr ⟨rfl, cmpCharListList_trans xs ys zs h1 h2⟩

theorem le_trans_of_strict {α : Type} (cmp : α → α → Ordering)
    (hEq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    {a b c : α} (hab : cmp a b ≠ .gt) (hbc : cmp b c ≠ .gt) : cmp a c ≠ .gt := by
  cases h1 : cmp a b with
  | gt => exact False.elim (hab h1)
  | eq =>
    have := (hEq a b).mp h1
    subst this
    exact hbc
  | lt =>
    cases h2 : cmp b c with
    | gt => exact False.elim (hbc h2)
    | eq =>
      have := (hEq b c).mp h2
      subst this
      rw [h1]; decide
    | lt =>
      rw [hTrans a b c h1 h2]; decide

theorem lt_of_lt_of_le_strict {α : Type} (cmp : α → α → Ordering)
    (hEq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hTrans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    {a b c : α} (hab : cmp a b = .lt) (hbc : cmp b c ≠ .gt) : cmp a c = .lt := by
  cases h2 : cmp b c with
  | gt => exact False.elim (hbc h2)
  | eq =>
    have := (hEq b c).mp h2
    subst this
    exact hab
  | lt => exact hTrans a b c hab h2

theorem gt_of_gt_of_le_strict {α : Type} (cmp : α → α → Ordering)
    (hEq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hAsymm : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (hTrans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    {a b c : α} (hkb : cmp a b = .gt) (hcb : cmp c b ≠ .gt) : cmp a c = .gt := by
  have hba : cmp b a = .lt := (hAsymm b a).mpr hkb
  cases h2 : cmp c b with
  | gt => exact False.elim (hcb h2)
  | eq =>
    have := (hEq c b).mp h2
    subst this
    exact hkb
  | lt =>
    exact (hAsymm c a).mp (hTrans c b a h2 hba)

end CampCite.Core
