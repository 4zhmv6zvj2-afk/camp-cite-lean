import CampCite.APA7.Ch09_Sort

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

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

private theorem lexOrd_asymm_step {α : Type} (f g : α → α → Ordering)
    (hfEq : ∀ x y, f x y = .eq ↔ f y x = .eq)
    (hfAsymm : ∀ x y, f x y = .lt ↔ f y x = .gt)
    (hgAsymm : ∀ x y, g x y = .lt ↔ g y x = .gt) (a b : α) :
    lexOrd (f a b) (g a b) = .lt ↔ lexOrd (f b a) (g b a) = .gt := by
  simp only [lexOrd_lt_iff, lexOrd_gt_iff, hfAsymm a b, hfEq a b, hgAsymm a b]

private theorem lexOrd_trans_step {α : Type} (f g : α → α → Ordering)
    (hfEqTrans : ∀ x y z, f x y = .eq → f y z = .eq → f x z = .eq)
    (hfEqLtL : ∀ x y z, f x y = .eq → f y z = .lt → f x z = .lt)
    (hfLtEqR : ∀ x y z, f x y = .lt → f y z = .eq → f x z = .lt)
    (hfTrans : ∀ x y z, f x y = .lt → f y z = .lt → f x z = .lt)
    (hgTrans : ∀ x y z, g x y = .lt → g y z = .lt → g x z = .lt) (a b c : α) :
    lexOrd (f a b) (g a b) = .lt → lexOrd (f b c) (g b c) = .lt →
    lexOrd (f a c) (g a c) = .lt := by
  simp only [lexOrd_lt_iff]
  rintro (h1 | ⟨hEq1, h1⟩) (h2 | ⟨hEq2, h2⟩)
  . exact Or.inl (hfTrans a b c h1 h2)
  . exact Or.inl (hfLtEqR a b c h1 hEq2)
  . exact Or.inl (hfEqLtL a b c hEq1 h2)
  . exact Or.inr ⟨hfEqTrans a b c hEq1 hEq2, hgTrans a b c h1 h2⟩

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

private theorem cmpContributorSortKey_eq_iff (a b : ContributorSortKey) :
    cmpContributorSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨p1, s1, t1⟩; rcases b with ⟨p2, s2, t2⟩
  simp [cmpContributorSortKey, lexOrd_eq_iff, cmpCharList_eq_iff]

private theorem cmpContributorSortKey_asymm (a b : ContributorSortKey) :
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

private theorem cmpContributorSortKey_trans (a b c : ContributorSortKey) :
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

private theorem cmpContributorSortKeyList_eq_iff :
    ∀ xs ys : List ContributorSortKey, cmpContributorSortKeyList xs ys = .eq ↔ xs = ys
  | [], [] => by simp [cmpContributorSortKeyList]
  | [], _ :: _ => by simp [cmpContributorSortKeyList]
  | _ :: _, [] => by simp [cmpContributorSortKeyList]
  | x :: xs, y :: ys => by
    simp only [cmpContributorSortKeyList, lexOrd_eq_iff, cmpContributorSortKey_eq_iff,
      cmpContributorSortKeyList_eq_iff xs ys, List.cons.injEq]

private theorem cmpContributorSortKeyList_asymm :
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

private theorem cmpContributorSortKeyList_trans :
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

private theorem cmpAPADateSortKey_eq_iff (a b : APADateSortKey) :
    cmpAPADateSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨g1, y1, m1, s1, d1, e1⟩
  rcases b with ⟨g2, y2, m2, s2, d2, e2⟩
  simp [cmpAPADateSortKey, lexOrd_eq_iff, cmpNat_eq_iff]

private theorem cmpAPADateSortKey_asymm (a b : APADateSortKey) :
    cmpAPADateSortKey a b = .lt ↔ cmpAPADateSortKey b a = .gt := by
  rcases a with ⟨g1, y1, m1, s1, d1, e1⟩
  rcases b with ⟨g2, y2, m2, s2, d2, e2⟩
  simp only [cmpAPADateSortKey, lexOrd_lt_iff, lexOrd_gt_iff, cmpNat_lt_iff, cmpNat_gt_iff, cmpNat_eq_iff]
  omega

private theorem cmpAPADateSortKey_trans (a b c : APADateSortKey) :
    cmpAPADateSortKey a b = .lt → cmpAPADateSortKey b c = .lt → cmpAPADateSortKey a c = .lt := by
  rcases a with ⟨g1, y1, m1, s1, d1, e1⟩
  rcases b with ⟨g2, y2, m2, s2, d2, e2⟩
  rcases c with ⟨g3, y3, m3, s3, d3, e3⟩
  simp only [cmpAPADateSortKey, lexOrd_lt_iff, cmpNat_lt_iff, cmpNat_eq_iff]
  omega

private theorem cmpVolumeSortKey_eq_iff (a b : VolumeSortKey) :
    cmpVolumeSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨k1, n1, t1⟩; rcases b with ⟨k2, n2, t2⟩
  simp [cmpVolumeSortKey, lexOrd_eq_iff, cmpNat_eq_iff, cmpCharList_eq_iff]

private theorem cmpVolumeSortKey_asymm (a b : VolumeSortKey) :
    cmpVolumeSortKey a b = .lt ↔ cmpVolumeSortKey b a = .gt := by
  rcases a with ⟨k1, n1, t1⟩; rcases b with ⟨k2, n2, t2⟩
  simp only [cmpVolumeSortKey, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpNat_lt_iff, cmpNat_gt_iff, cmpNat_eq_iff, cmpCharList_asymm t1 t2]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

private theorem cmpVolumeSortKey_trans (a b c : VolumeSortKey) :
    cmpVolumeSortKey a b = .lt → cmpVolumeSortKey b c = .lt → cmpVolumeSortKey a c = .lt := by
  rcases a with ⟨k1, n1, t1⟩; rcases b with ⟨k2, n2, t2⟩; rcases c with ⟨k3, n3, t3⟩
  simp only [cmpVolumeSortKey, lexOrd_lt_iff, cmpNat_lt_iff, cmpNat_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩)
  . exact Or.inl (Nat.lt_trans h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (Nat.lt_trans h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, cmpCharList_trans t1 t2 t3 h1 h2⟩⟩

theorem apaCompareKey_eq_iff (k1 k2 : APASortKey) : apaCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1, v1⟩; rcases k2 with ⟨c2, d2, t2, v2⟩
  simp [apaCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpAPADateSortKey_eq_iff, cmpCharList_eq_iff, cmpVolumeSortKey_eq_iff]

theorem apaCompareKey_asymm (k1 k2 : APASortKey) :
    apaCompareKey k1 k2 = .lt ↔ apaCompareKey k2 k1 = .gt := by
  rcases k1 with ⟨c1, d1, t1, v1⟩; rcases k2 with ⟨c2, d2, t2, v2⟩
  simp only [apaCompareKey, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpContributorSortKeyList_asymm c1 c2, cmpContributorSortKeyList_eq_iff,
    cmpAPADateSortKey_asymm d1 d2, cmpAPADateSortKey_eq_iff,
    cmpCharList_asymm t1 t2, cmpCharList_eq_iff, cmpVolumeSortKey_asymm v1 v2]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h | ⟨rfl, h⟩⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h | ⟨rfl, h⟩⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩

theorem apaCompareKey_lt_irrefl (k : APASortKey) : apaCompareKey k k ≠ .lt := by
  have hEq : apaCompareKey k k = .eq := (apaCompareKey_eq_iff k k).mpr rfl
  rw [hEq]
  intro h; cases h

theorem apaCompareKey_lt_trans (k1 k2 k3 : APASortKey) :
    apaCompareKey k1 k2 = .lt → apaCompareKey k2 k3 = .lt → apaCompareKey k1 k3 = .lt := by
  rcases k1 with ⟨c1, d1, t1, v1⟩
  rcases k2 with ⟨c2, d2, t2, v2⟩
  rcases k3 with ⟨c3, d3, t3, v3⟩
  simp only [apaCompareKey, lexOrd_lt_iff, cmpContributorSortKeyList_eq_iff,
    cmpAPADateSortKey_eq_iff, cmpCharList_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩⟩)
  . exact Or.inl (cmpContributorSortKeyList_trans c1 c2 c3 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (cmpAPADateSortKey_trans d1 d2 d3 h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (cmpCharList_trans t1 t2 t3 h1 h2)⟩⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h1⟩⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h2⟩⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, cmpVolumeSortKey_trans v1 v2 v3 h1 h2⟩⟩⟩

private theorem cleanText_eq_of_chars {a b : CleanText} (h : a.chars = b.chars) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

theorem apaCompareRecord_eq_iff (r1 r2 : APARecord) :
    apaCompareRecord r1 r2 = .eq ↔ makeAPASortKey r1 = makeAPASortKey r2 ∧ r1.id = r2.id := by
  simp only [apaCompareRecord, lexOrd_eq_iff, apaCompareKey_eq_iff, cmpCharList_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, cleanText_eq_of_chars h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrArg CleanText.chars h2⟩⟩

theorem apaCompareRecord_asymm (r1 r2 : APARecord) :
    apaCompareRecord r1 r2 = .lt ↔ apaCompareRecord r2 r1 = .gt := by
  simp only [apaCompareRecord, lexOrd_lt_iff, lexOrd_gt_iff,
    apaCompareKey_asymm (makeAPASortKey r1) (makeAPASortKey r2),
    apaCompareKey_eq_iff, cmpCharList_asymm r1.id.chars r2.id.chars]
  constructor
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩

theorem apaCompareRecord_lt_irrefl (r : APARecord) : apaCompareRecord r r ≠ .lt := by
  have hEq : apaCompareRecord r r = .eq := (apaCompareRecord_eq_iff r r).mpr ⟨rfl, rfl⟩
  rw [hEq]
  intro h; cases h

theorem apaCompareRecord_lt_trans (r1 r2 r3 : APARecord) :
    apaCompareRecord r1 r2 = .lt → apaCompareRecord r2 r3 = .lt → apaCompareRecord r1 r3 = .lt := by
  simp only [apaCompareRecord, lexOrd_lt_iff, apaCompareKey_eq_iff]
  rintro (h1 | ⟨hEq1, h1⟩) (h2 | ⟨hEq2, h2⟩)
  . exact Or.inl (apaCompareKey_lt_trans _ _ _ h1 h2)
  . rw [← hEq2]; exact Or.inl h1
  . rw [hEq1]; exact Or.inl h2
  . exact Or.inr ⟨hEq1.trans hEq2, cmpCharList_trans _ _ _ h1 h2⟩

theorem apaCompareRecord_trichotomy (r1 r2 : APARecord) (hNe : r1.id ≠ r2.id) :
    apaCompareRecord r1 r2 = .lt ∨ apaCompareRecord r1 r2 = .gt := by
  cases h : apaCompareRecord r1 r2 with
  | lt => exact Or.inl rfl
  | gt => exact Or.inr rfl
  | eq =>
    have ⟨_, hId⟩ := (apaCompareRecord_eq_iff r1 r2).mp h
    exact False.elim (hNe hId)

theorem sortRecords_sorted (rs : List APARecord) :
    isSortedBy apaCompareRecord (sortRecords rs) = true :=
  mergeSort_sorted apaCompareRecord apaCompareRecord_asymm rs

end CampCite.APA7.Proofs
