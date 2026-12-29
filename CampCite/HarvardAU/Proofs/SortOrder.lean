import CampCite.HarvardAU.UNSW_Sort

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

private theorem cmpUNSWDateSortKey_eq_iff (a b : UNSWDateSortKey) :
    cmpUNSWDateSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨g1, y1, e1⟩
  rcases b with ⟨g2, y2, e2⟩
  simp [cmpUNSWDateSortKey, lexOrd_eq_iff, cmpNat_eq_iff]

private theorem cmpUNSWDateSortKey_asymm (a b : UNSWDateSortKey) :
    cmpUNSWDateSortKey a b = .lt ↔ cmpUNSWDateSortKey b a = .gt := by
  rcases a with ⟨g1, y1, e1⟩
  rcases b with ⟨g2, y2, e2⟩
  simp only [cmpUNSWDateSortKey, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpNat_lt_iff, cmpNat_gt_iff, cmpNat_eq_iff]
  omega

private theorem cmpUNSWDateSortKey_trans (a b c : UNSWDateSortKey) :
    cmpUNSWDateSortKey a b = .lt → cmpUNSWDateSortKey b c = .lt →
    cmpUNSWDateSortKey a c = .lt := by
  rcases a with ⟨g1, y1, e1⟩
  rcases b with ⟨g2, y2, e2⟩
  rcases c with ⟨g3, y3, e3⟩
  simp only [cmpUNSWDateSortKey, lexOrd_lt_iff, cmpNat_lt_iff, cmpNat_eq_iff]
  omega

theorem unswCompareKey_eq_iff (k1 k2 : UNSWSortKey) :
    unswCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp [unswCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpUNSWDateSortKey_eq_iff, cmpCharList_eq_iff]

theorem unswCompareKey_asymm (k1 k2 : UNSWSortKey) :
    unswCompareKey k1 k2 = .lt ↔ unswCompareKey k2 k1 = .gt := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp only [unswCompareKey, lexOrd_lt_iff, lexOrd_gt_iff,
    cmpContributorSortKeyList_asymm c1 c2, cmpContributorSortKeyList_eq_iff,
    cmpUNSWDateSortKey_asymm d1 d2, cmpUNSWDateSortKey_eq_iff,
    cmpCharList_asymm t1 t2]
  constructor
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  . rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    . exact Or.inl h
    . exact Or.inr ⟨rfl, Or.inl h⟩
    . exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem unswCompareKey_lt_irrefl (k : UNSWSortKey) : unswCompareKey k k ≠ .lt := by
  have hEq : unswCompareKey k k = .eq := (unswCompareKey_eq_iff k k).mpr rfl
  rw [hEq]
  intro h; cases h

theorem unswCompareKey_lt_trans (k1 k2 k3 : UNSWSortKey) :
    unswCompareKey k1 k2 = .lt → unswCompareKey k2 k3 = .lt → unswCompareKey k1 k3 = .lt := by
  rcases k1 with ⟨c1, d1, t1⟩
  rcases k2 with ⟨c2, d2, t2⟩
  rcases k3 with ⟨c3, d3, t3⟩
  simp only [unswCompareKey, lexOrd_lt_iff, cmpContributorSortKeyList_eq_iff,
    cmpUNSWDateSortKey_eq_iff]
  rintro (h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩) (h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩)
  . exact Or.inl (cmpContributorSortKeyList_trans c1 c2 c3 h1 h2)
  . exact Or.inl h1
  . exact Or.inl h1
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl (cmpUNSWDateSortKey_trans d1 d2 d3 h1 h2)⟩
  . exact Or.inr ⟨rfl, Or.inl h1⟩
  . exact Or.inl h2
  . exact Or.inr ⟨rfl, Or.inl h2⟩
  . exact Or.inr ⟨rfl, Or.inr ⟨rfl, cmpCharList_trans t1 t2 t3 h1 h2⟩⟩

theorem unswCompareRecord_eq_iff (r1 r2 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .eq ↔ makeUNSWSortKey r1 = makeUNSWSortKey r2 ∧ r1.id = r2.id := by
  simp only [unswCompareRecord, unswCompareKeyed, lexOrd_eq_iff, unswCompareKey_eq_iff, cmpCharList_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, cleanText_eq_of_chars h2⟩,
         fun ⟨h1, h2⟩ => ⟨h1, congrArg CleanText.chars h2⟩⟩

theorem unswCompareRecord_asymm (r1 r2 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .lt ↔ unswCompareRecord r2 r1 = .gt := by
  simp only [unswCompareRecord, unswCompareKeyed, lexOrd_lt_iff, lexOrd_gt_iff,
    unswCompareKey_asymm (makeUNSWSortKey r1) (makeUNSWSortKey r2),
    unswCompareKey_eq_iff, cmpCharList_asymm r1.id.chars r2.id.chars]
  constructor
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩

theorem unswCompareRecord_lt_irrefl (r : HarvardAURecord) : unswCompareRecord r r ≠ .lt := by
  have hEq : unswCompareRecord r r = .eq := (unswCompareRecord_eq_iff r r).mpr ⟨rfl, rfl⟩
  rw [hEq]
  intro h; cases h

theorem unswCompareRecord_lt_trans (r1 r2 r3 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .lt → unswCompareRecord r2 r3 = .lt →
    unswCompareRecord r1 r3 = .lt := by
  simp only [unswCompareRecord, unswCompareKeyed, lexOrd_lt_iff, unswCompareKey_eq_iff]
  rintro (h1 | ⟨hEq1, h1⟩) (h2 | ⟨hEq2, h2⟩)
  . exact Or.inl (unswCompareKey_lt_trans _ _ _ h1 h2)
  . rw [← hEq2]; exact Or.inl h1
  . rw [hEq1]; exact Or.inl h2
  . exact Or.inr ⟨hEq1.trans hEq2, cmpCharList_trans _ _ _ h1 h2⟩

theorem unswCompareRecord_trichotomy (r1 r2 : HarvardAURecord) (hNe : r1.id ≠ r2.id) :
    unswCompareRecord r1 r2 = .lt ∨ unswCompareRecord r1 r2 = .gt := by
  cases h : unswCompareRecord r1 r2 with
  | lt => exact Or.inl rfl
  | gt => exact Or.inr rfl
  | eq =>
    have ⟨_, hId⟩ := (unswCompareRecord_eq_iff r1 r2).mp h
    exact False.elim (hNe hId)

theorem unswCompareKeyed_asymm (a b : UNSWSortKey × HarvardAURecord) :
    unswCompareKeyed a b = .lt ↔ unswCompareKeyed b a = .gt := by
  simp only [unswCompareKeyed, lexOrd_lt_iff, lexOrd_gt_iff,
    unswCompareKey_asymm a.1 b.1, unswCompareKey_eq_iff,
    cmpCharList_asymm a.2.id.chars b.2.id.chars]
  constructor
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩
  . rintro (h | ⟨hEq, h⟩)
    . exact Or.inl h
    . exact Or.inr ⟨hEq.symm, h⟩

private theorem isSortedBy_map_keyed :
    ∀ xs : List (UNSWSortKey × HarvardAURecord),
      (∀ p ∈ xs, p.1 = makeUNSWSortKey p.2) →
      isSortedBy unswCompareKeyed xs = true →
      isSortedBy unswCompareRecord (xs.map Prod.snd) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p1 :: p2 :: rest, hKey, hSorted => by
    have h1 : p1.1 = makeUNSWSortKey p1.2 := hKey p1 (by simp)
    have h2 : p2.1 = makeUNSWSortKey p2.2 := hKey p2 (by simp)
    simp only [isSortedBy, Bool.and_eq_true] at hSorted
    simp only [List.map_cons, isSortedBy, Bool.and_eq_true, unswCompareRecord]
    have hHead : (unswCompareKeyed (makeUNSWSortKey p1.2, p1.2)
        (makeUNSWSortKey p2.2, p2.2) != .gt) = true := by
      rw [← h1, ← h2]
      exact hSorted.1
    exact ⟨hHead, isSortedBy_map_keyed (p2 :: rest)
      (fun q hq => hKey q (List.mem_cons_of_mem p1 hq)) hSorted.2⟩

theorem sortRecords_sorted (rs : List HarvardAURecord) :
    isSortedBy unswCompareRecord (sortRecords rs) = true := by
  unfold sortRecords
  apply isSortedBy_map_keyed
  . intro p hp
    rw [mem_mergeSort, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩
    rfl
  . exact mergeSort_sorted unswCompareKeyed unswCompareKeyed_asymm _

theorem unsw_dated_precedes_nodate :
    cmpUNSWDateSortKey (unswDateSortKey (.published { year := 2024 }))
      (unswDateSortKey .noDate) = .lt := rfl

theorem unsw_nodate_precedes_in_press :
    cmpUNSWDateSortKey (unswDateSortKey .noDate)
      (unswDateSortKey .inPress) = .lt := rfl

theorem unsw_legal_embedded_year_precedes_nodate :
    let recCase : HarvardAURecord :=
      { id := ct "c_harbour"
        harvardSection := .aglc_case
        title := { tokens := [.properNoun (ct "Harbour"), .plainWord (ct "v"), .properNoun (ct "Bayside"), .plainWord (ct "(No 2)")] }
        legalCitation := some (ct "(1992) 175 CLR 1") }
    cmpUNSWDateSortKey (unswRecordDateSortKey recCase) (unswDateSortKey .noDate) = .lt := rfl

end CampCite.HarvardAU.Proofs
