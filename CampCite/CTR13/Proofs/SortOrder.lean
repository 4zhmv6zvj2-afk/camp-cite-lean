import CampCite.CTR13.Sort

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13

private theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]; omega
  . by_cases h2 : a > b
    . simp [h1, h2]; omega
    . simp [h1, h2]; omega

private theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]
  . by_cases h2 : a > b
    . simp [h1, h2]
    . simp [h1, h2]

private theorem cmpNat_gt_iff (a b : Nat) : cmpNat a b = .gt ↔ b < a := by
  unfold cmpNat
  by_cases h1 : a < b
  . simp [h1]; omega
  . by_cases h2 : a > b
    . simp [h1, h2]
    . simp [h1, h2]

private theorem cmpChar_eq_iff (a b : Char) : cmpChar a b = .eq ↔ a = b := by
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

private theorem cmpChar_asymm (a b : Char) : cmpChar a b = .lt ↔ cmpChar b a = .gt := by
  rw [cmpChar, cmpChar, cmpNat_lt_iff, cmpNat_gt_iff]

private theorem cmpChar_trans (a b c : Char) :
    cmpChar a b = .lt → cmpChar b c = .lt → cmpChar a c = .lt := by
  rw [cmpChar, cmpChar, cmpChar, cmpNat_lt_iff, cmpNat_lt_iff, cmpNat_lt_iff]
  omega

private theorem lexOrd_eq_iff (o1 o2 : Ordering) : lexOrd o1 o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
  cases o1 <;> simp [lexOrd]

private theorem lexOrd_lt_iff (o1 o2 : Ordering) :
    lexOrd o1 o2 = .lt ↔ o1 = .lt ∨ (o1 = .eq ∧ o2 = .lt) := by
  cases o1 <;> simp [lexOrd]

private theorem lexOrd_gt_iff (o1 o2 : Ordering) :
    lexOrd o1 o2 = .gt ↔ o1 = .gt ∨ (o1 = .eq ∧ o2 = .gt) := by
  cases o1 <;> simp [lexOrd]

private theorem cmpCharList_eq_iff : ∀ xs ys : List Char, cmpCharList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpCharList]
  | [], _ :: _ => by simp [cmpCharList]
  | _ :: _, [] => by simp [cmpCharList]
  | x :: xs, y :: ys => by
    simp only [cmpCharList, lexOrd_eq_iff, cmpChar_eq_iff, cmpCharList_eq_iff xs ys, List.cons.injEq]

private theorem cmpCharList_asymm :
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

private theorem cmpCharList_trans :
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

private theorem cmpCharListList_eq_iff : ∀ xs ys : List (List Char), cmpCharListList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpCharListList]
  | [], _ :: _ => by simp [cmpCharListList]
  | _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys => by
    simp only [cmpCharListList, lexOrd_eq_iff, cmpCharList_eq_iff, cmpCharListList_eq_iff xs ys, List.cons.injEq]

private theorem cmpCharListList_asymm :
    ∀ xs ys : List (List Char), cmpCharListList xs ys = .lt ↔ cmpCharListList ys xs = .gt
  | [], [] => by simp [cmpCharListList]
  | [], _ :: _ => by simp [cmpCharListList]
  | _ :: _, [] => by simp [cmpCharListList]
  | x :: xs, y :: ys => by
    simp only [cmpCharListList, lexOrd_lt_iff, lexOrd_gt_iff, cmpCharList_asymm x y,
      cmpCharList_eq_iff, cmpCharListList_asymm xs ys]
    constructor
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩
    . rintro (h | ⟨rfl, h⟩)
      . exact Or.inl h
      . exact Or.inr ⟨rfl, h⟩

private theorem cmpCharListList_trans :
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

private theorem cmpNatPair_eq_iff (a b : Nat × Nat) : cmpNatPair a b = .eq ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [cmpNatPair, lexOrd_eq_iff, cmpNat_eq_iff]

private theorem cmpNatPair_asymm (a b : Nat × Nat) :
    cmpNatPair a b = .lt ↔ cmpNatPair b a = .gt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [cmpNatPair, lexOrd_lt_iff, lexOrd_gt_iff, cmpNat_lt_iff, cmpNat_gt_iff, cmpNat_eq_iff]
  constructor
  . rintro (h | ⟨rfl, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, h⟩
  . rintro (h | ⟨rfl, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, h⟩

private theorem cmpNatPair_trans (a b c : Nat × Nat) :
    cmpNatPair a b = .lt → cmpNatPair b c = .lt → cmpNatPair a c = .lt := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp only [cmpNatPair, lexOrd_lt_iff, cmpNat_lt_iff, cmpNat_eq_iff]
  omega

theorem ctrCompareKey_eq_iff (k1 k2 : SortKey) : ctrCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp [ctrCompareKey, lexOrd_eq_iff, cmpCharListList_eq_iff, cmpNatPair_eq_iff, cmpCharList_eq_iff]

theorem ctrCompareKey_asymm (k1 k2 : SortKey) :
    ctrCompareKey k1 k2 = .lt ↔ ctrCompareKey k2 k1 = .gt := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp only [ctrCompareKey, lexOrd_lt_iff, lexOrd_gt_iff, cmpCharListList_asymm c1 c2,
    cmpCharListList_eq_iff, cmpNatPair_asymm d1 d2, cmpNatPair_eq_iff, cmpCharList_asymm t1 t2]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem ctrCompareKey_lt_irrefl (k : SortKey) : ctrCompareKey k k ≠ .lt := by
  have hEq : ctrCompareKey k k = .eq := (ctrCompareKey_eq_iff k k).mpr rfl
  rw [hEq]
  intro h; cases h

theorem ctrCompareKey_lt_trans (k1 k2 k3 : SortKey) :
    ctrCompareKey k1 k2 = .lt → ctrCompareKey k2 k3 = .lt → ctrCompareKey k1 k3 = .lt := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩; rcases k3 with ⟨c3, d3, t3⟩
  simp only [ctrCompareKey, lexOrd_lt_iff, cmpCharListList_eq_iff, cmpNatPair_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩)
  . exact Or.inl (cmpCharListList_trans c1 c2 c3 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (cmpNatPair_trans d1 d2 d3 h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, cmpCharList_trans t1 t2 t3 h1 h2⟩⟩

private theorem cleanText_eq_of_chars {a b : CleanText} (h : a.chars = b.chars) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

theorem ctrCompareRecord_eq_iff (r1 r2 : CTRRecord) :
    ctrCompareRecord r1 r2 = .eq ↔ makeSortKey r1 = makeSortKey r2 ∧ r1.id = r2.id := by
  simp only [ctrCompareRecord, lexOrd_eq_iff, ctrCompareKey_eq_iff, cmpCharList_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, cleanText_eq_of_chars h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrArg CleanText.chars h2⟩⟩

theorem ctrCompareRecord_asymm (r1 r2 : CTRRecord) :
    ctrCompareRecord r1 r2 = .lt ↔ ctrCompareRecord r2 r1 = .gt := by
  simp only [ctrCompareRecord, lexOrd_lt_iff, lexOrd_gt_iff,
    ctrCompareKey_asymm (makeSortKey r1) (makeSortKey r2),
    ctrCompareKey_eq_iff, cmpCharList_asymm r1.id.chars r2.id.chars]
  constructor
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩

theorem ctrCompareRecord_lt_irrefl (r : CTRRecord) : ctrCompareRecord r r ≠ .lt := by
  have hEq : ctrCompareRecord r r = .eq := (ctrCompareRecord_eq_iff r r).mpr ⟨rfl, rfl⟩
  rw [hEq]
  intro h; cases h

theorem ctrCompareRecord_lt_trans (r1 r2 r3 : CTRRecord) :
    ctrCompareRecord r1 r2 = .lt → ctrCompareRecord r2 r3 = .lt → ctrCompareRecord r1 r3 = .lt := by
  simp only [ctrCompareRecord, lexOrd_lt_iff, ctrCompareKey_eq_iff]
  rintro (h1 | ⟨hEq1, h1⟩) (h2 | ⟨hEq2, h2⟩)
  . exact Or.inl (ctrCompareKey_lt_trans _ _ _ h1 h2)
  . rw [← hEq2]; exact Or.inl h1
  . rw [hEq1]; exact Or.inl h2
  . exact Or.inr ⟨hEq1.trans hEq2, cmpCharList_trans _ _ _ h1 h2⟩

/-- Distinct-ID records are strictly totally ordered by `ctrCompareRecord`. -/
theorem ctrCompareRecord_trichotomy (r1 r2 : CTRRecord) (hNe : r1.id ≠ r2.id) :
    ctrCompareRecord r1 r2 = .lt ∨ ctrCompareRecord r1 r2 = .gt := by
  cases h : ctrCompareRecord r1 r2 with
  | lt => exact Or.inl rfl
  | gt => exact Or.inr rfl
  | eq =>
    have ⟨_, hId⟩ := (ctrCompareRecord_eq_iff r1 r2).mp h
    exact False.elim (hNe hId)

private theorem ctrCompareRecord_not_gt_trans (a b c : CTRRecord)
    (h1 : ctrCompareRecord a b != .gt) (h2 : ctrCompareRecord b c != .gt) :
    ctrCompareRecord a c != .gt := by
  cases hab : ctrCompareRecord a b with
  | gt => simp [hab] at h1
  | eq =>
    have ⟨hk, hid⟩ := (ctrCompareRecord_eq_iff a b).mp hab
    have hEq : ctrCompareRecord a c = ctrCompareRecord b c := by
      simp [ctrCompareRecord, hk, congrArg CleanText.chars hid]
    rw [hEq]; exact h2
  | lt =>
    cases hbc : ctrCompareRecord b c with
    | gt => simp [hbc] at h2
    | eq =>
      have ⟨hk, hid⟩ := (ctrCompareRecord_eq_iff b c).mp hbc
      have hEq : ctrCompareRecord a c = ctrCompareRecord a b := by
        simp [ctrCompareRecord, hk, congrArg CleanText.chars hid]
      rw [hEq, hab]; rfl
    | lt =>
      have hlt := ctrCompareRecord_lt_trans a b c hab hbc
      rw [hlt]; rfl

private theorem insertRecord_sorted (r : CTRRecord) (xs : List CTRRecord)
    (hSorted : isSortedBy ctrCompareRecord xs = true) :
    isSortedBy ctrCompareRecord (insertRecord r xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold insertRecord
    cases hCmp : ctrCompareRecord r x with
    | lt | eq =>
      simp [isSortedBy, hCmp, hSorted]
    | gt =>
      have hxr : ctrCompareRecord x r = .lt := (ctrCompareRecord_asymm x r).mpr hCmp
      cases xs with
      | nil =>
        simp [insertRecord, isSortedBy, hxr]
      | cons y ys =>
        simp only [isSortedBy, Bool.and_eq_true] at hSorted
        have ihSorted := ih hSorted.2
        unfold insertRecord at ihSorted ⊢
        cases hCmp2 : ctrCompareRecord r y with
        | lt | eq =>
          simp only [hCmp2] at ihSorted
          simp only [isSortedBy, hxr, hCmp2, Bool.and_eq_true] at ihSorted ⊢
          exact ⟨rfl, ihSorted⟩
        | gt =>
          simp only [hCmp2] at ihSorted
          simp only [isSortedBy, Bool.and_eq_true]
          exact ⟨hSorted.1, ihSorted⟩

theorem sortRecords_sorted (rs : List CTRRecord) :
    isSortedBy ctrCompareRecord (sortRecords rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    exact insertRecord_sorted r (sortRecords rest) ih

end CampCite.CTR13.Proofs
