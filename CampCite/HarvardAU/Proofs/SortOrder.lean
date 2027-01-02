import CampCite.Core.OrderProofs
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
    unswCompareKey k1 k2 = .lt ↔ unswCompareKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpUNSWDateSortKey cmpUNSWDateSortKey_eq_iff cmpUNSWDateSortKey_asymm
      (cmpCharList_asymm k1.titleKey k2.titleKey))

theorem unswCompareKey_lt_irrefl (k : UNSWSortKey) : unswCompareKey k k ≠ .lt :=
  strict_lt_irrefl_of_eq_iff unswCompareKey unswCompareKey_eq_iff k

theorem unswCompareKey_lt_trans (k1 k2 k3 : UNSWSortKey) :
    unswCompareKey k1 k2 = .lt → unswCompareKey k2 k3 = .lt → unswCompareKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpUNSWDateSortKey cmpUNSWDateSortKey_eq_iff cmpUNSWDateSortKey_trans
      (cmpCharList_trans k1.titleKey k2.titleKey k3.titleKey))

theorem unswCompareRecord_eq_iff (r1 r2 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .eq ↔ makeUNSWSortKey r1 = makeUNSWSortKey r2 ∧ r1.id = r2.id :=
  recordCmp_eq_iff unswCompareKey unswCompareKey_eq_iff makeUNSWSortKey HarvardAURecord.id r1 r2

theorem unswCompareRecord_asymm (r1 r2 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .lt ↔ unswCompareRecord r2 r1 = .gt :=
  recordCmp_asymm unswCompareKey unswCompareKey_eq_iff unswCompareKey_asymm
    makeUNSWSortKey HarvardAURecord.id r1 r2

theorem unswCompareRecord_lt_irrefl (r : HarvardAURecord) : unswCompareRecord r r ≠ .lt :=
  recordCmp_lt_irrefl unswCompareKey unswCompareKey_eq_iff makeUNSWSortKey HarvardAURecord.id r

theorem unswCompareRecord_lt_trans (r1 r2 r3 : HarvardAURecord) :
    unswCompareRecord r1 r2 = .lt → unswCompareRecord r2 r3 = .lt →
    unswCompareRecord r1 r3 = .lt :=
  recordCmp_lt_trans unswCompareKey unswCompareKey_eq_iff unswCompareKey_lt_trans
    makeUNSWSortKey HarvardAURecord.id r1 r2 r3

theorem unswCompareRecord_trichotomy (r1 r2 : HarvardAURecord) (hNe : r1.id ≠ r2.id) :
    unswCompareRecord r1 r2 = .lt ∨ unswCompareRecord r1 r2 = .gt :=
  recordCmp_trichotomy unswCompareKey unswCompareKey_eq_iff makeUNSWSortKey HarvardAURecord.id r1 r2 hNe

theorem unswCompareKeyed_asymm (a b : UNSWSortKey × HarvardAURecord) :
    unswCompareKeyed a b = .lt ↔ unswCompareKeyed b a = .gt :=
  recordCmp_asymm unswCompareKey unswCompareKey_eq_iff unswCompareKey_asymm
    Prod.fst (fun p : UNSWSortKey × HarvardAURecord => p.2.id) a b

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
