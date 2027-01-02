import CampCite.Core.OrderProofs
import CampCite.APA7.Ch09_Sort

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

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
    cmpVolumeSortKey a b = .lt ↔ cmpVolumeSortKey b a = .gt :=
  lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
    (lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm (cmpCharList_asymm a.text b.text))

private theorem cmpVolumeSortKey_trans (a b c : VolumeSortKey) :
    cmpVolumeSortKey a b = .lt → cmpVolumeSortKey b c = .lt → cmpVolumeSortKey a c = .lt :=
  lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
    (lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans (cmpCharList_trans a.text b.text c.text))

theorem apaCompareKey_eq_iff (k1 k2 : APASortKey) : apaCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1, v1⟩; rcases k2 with ⟨c2, d2, t2, v2⟩
  simp [apaCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpAPADateSortKey_eq_iff, cmpCharList_eq_iff, cmpVolumeSortKey_eq_iff]

theorem apaCompareKey_asymm (k1 k2 : APASortKey) :
    apaCompareKey k1 k2 = .lt ↔ apaCompareKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpAPADateSortKey cmpAPADateSortKey_eq_iff cmpAPADateSortKey_asymm
      (lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
        (cmpVolumeSortKey_asymm k1.volumeKey k2.volumeKey)))

theorem apaCompareKey_lt_irrefl (k : APASortKey) : apaCompareKey k k ≠ .lt :=
  strict_lt_irrefl_of_eq_iff apaCompareKey apaCompareKey_eq_iff k

theorem apaCompareKey_lt_trans (k1 k2 k3 : APASortKey) :
    apaCompareKey k1 k2 = .lt → apaCompareKey k2 k3 = .lt → apaCompareKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpAPADateSortKey cmpAPADateSortKey_eq_iff cmpAPADateSortKey_trans
      (lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
        (cmpVolumeSortKey_trans k1.volumeKey k2.volumeKey k3.volumeKey)))

theorem apaCompareRecord_eq_iff (r1 r2 : APARecord) :
    apaCompareRecord r1 r2 = .eq ↔ makeAPASortKey r1 = makeAPASortKey r2 ∧ r1.id = r2.id :=
  recordCmp_eq_iff apaCompareKey apaCompareKey_eq_iff makeAPASortKey APARecord.id r1 r2

theorem apaCompareRecord_asymm (r1 r2 : APARecord) :
    apaCompareRecord r1 r2 = .lt ↔ apaCompareRecord r2 r1 = .gt :=
  recordCmp_asymm apaCompareKey apaCompareKey_eq_iff apaCompareKey_asymm makeAPASortKey APARecord.id r1 r2

theorem apaCompareRecord_lt_irrefl (r : APARecord) : apaCompareRecord r r ≠ .lt :=
  recordCmp_lt_irrefl apaCompareKey apaCompareKey_eq_iff makeAPASortKey APARecord.id r

theorem apaCompareRecord_lt_trans (r1 r2 r3 : APARecord) :
    apaCompareRecord r1 r2 = .lt → apaCompareRecord r2 r3 = .lt → apaCompareRecord r1 r3 = .lt :=
  recordCmp_lt_trans apaCompareKey apaCompareKey_eq_iff apaCompareKey_lt_trans makeAPASortKey APARecord.id r1 r2 r3

theorem apaCompareRecord_trichotomy (r1 r2 : APARecord) (hNe : r1.id ≠ r2.id) :
    apaCompareRecord r1 r2 = .lt ∨ apaCompareRecord r1 r2 = .gt :=
  recordCmp_trichotomy apaCompareKey apaCompareKey_eq_iff makeAPASortKey APARecord.id r1 r2 hNe

theorem sortRecords_sorted (rs : List APARecord) :
    isSortedBy apaCompareRecord (sortRecords rs) = true :=
  mergeSort_sorted apaCompareRecord apaCompareRecord_asymm rs

end CampCite.APA7.Proofs
