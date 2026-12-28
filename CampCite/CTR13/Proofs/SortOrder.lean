import CampCite.CTR13.Sort

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13

theorem ctrCompareKey_eq_iff (k1 k2 : SortKey) : ctrCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp [ctrCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff, cmpNatTriple_eq_iff, cmpCharList_eq_iff]

theorem ctrCompareKey_asymm (k1 k2 : SortKey) :
    ctrCompareKey k1 k2 = .lt ↔ ctrCompareKey k2 k1 = .gt := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp only [ctrCompareKey, lexOrd_lt_iff, lexOrd_gt_iff, cmpContributorSortKeyList_asymm c1 c2,
    cmpContributorSortKeyList_eq_iff, cmpNatTriple_asymm d1 d2, cmpNatTriple_eq_iff, cmpCharList_asymm t1 t2]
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
  simp only [ctrCompareKey, lexOrd_lt_iff, cmpContributorSortKeyList_eq_iff, cmpNatTriple_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩)
  . exact Or.inl (cmpContributorSortKeyList_trans c1 c2 c3 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (cmpNatTriple_trans d1 d2 d3 h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, cmpCharList_trans t1 t2 t3 h1 h2⟩⟩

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

theorem sortRecords_sorted (rs : List CTRRecord) :
    isSortedBy ctrCompareRecord (sortRecords rs) = true :=
  mergeSort_sorted ctrCompareRecord ctrCompareRecord_asymm rs

end CampCite.CTR13.Proofs
