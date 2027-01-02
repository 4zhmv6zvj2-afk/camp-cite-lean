import CampCite.Core.OrderProofs
import CampCite.CTR13.Sort
import CampCite.CTR13.Disambiguate
import CampCite.CTR13.Bibliography

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13

theorem ctrCompareKey_eq_iff (k1 k2 : SortKey) : ctrCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1⟩; rcases k2 with ⟨c2, d2, t2⟩
  simp [ctrCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff, cmpNatTriple_eq_iff, cmpCharList_eq_iff]

theorem ctrCompareKey_asymm (k1 k2 : SortKey) :
    ctrCompareKey k1 k2 = .lt ↔ ctrCompareKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpNatTriple cmpNatTriple_eq_iff cmpNatTriple_asymm
      (cmpCharList_asymm k1.titleKey k2.titleKey))

theorem ctrCompareKey_lt_irrefl (k : SortKey) : ctrCompareKey k k ≠ .lt :=
  strict_lt_irrefl_of_eq_iff ctrCompareKey ctrCompareKey_eq_iff k

theorem ctrCompareKey_lt_trans (k1 k2 k3 : SortKey) :
    ctrCompareKey k1 k2 = .lt → ctrCompareKey k2 k3 = .lt → ctrCompareKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpNatTriple cmpNatTriple_eq_iff cmpNatTriple_trans
      (cmpCharList_trans k1.titleKey k2.titleKey k3.titleKey))

theorem ctrCompareRecord_eq_iff (r1 r2 : CTRRecord) :
    ctrCompareRecord r1 r2 = .eq ↔ makeSortKey r1 = makeSortKey r2 ∧ r1.id = r2.id :=
  recordCmp_eq_iff ctrCompareKey ctrCompareKey_eq_iff makeSortKey CTRRecord.id r1 r2

theorem ctrCompareRecord_asymm (r1 r2 : CTRRecord) :
    ctrCompareRecord r1 r2 = .lt ↔ ctrCompareRecord r2 r1 = .gt :=
  recordCmp_asymm ctrCompareKey ctrCompareKey_eq_iff ctrCompareKey_asymm makeSortKey CTRRecord.id r1 r2

theorem ctrCompareRecord_lt_irrefl (r : CTRRecord) : ctrCompareRecord r r ≠ .lt :=
  recordCmp_lt_irrefl ctrCompareKey ctrCompareKey_eq_iff makeSortKey CTRRecord.id r

theorem ctrCompareRecord_lt_trans (r1 r2 r3 : CTRRecord) :
    ctrCompareRecord r1 r2 = .lt → ctrCompareRecord r2 r3 = .lt → ctrCompareRecord r1 r3 = .lt :=
  recordCmp_lt_trans ctrCompareKey ctrCompareKey_eq_iff ctrCompareKey_lt_trans makeSortKey CTRRecord.id r1 r2 r3

/-- Distinct-ID records are strictly totally ordered by `ctrCompareRecord`. -/
theorem ctrCompareRecord_trichotomy (r1 r2 : CTRRecord) (hNe : r1.id ≠ r2.id) :
    ctrCompareRecord r1 r2 = .lt ∨ ctrCompareRecord r1 r2 = .gt :=
  recordCmp_trichotomy ctrCompareKey ctrCompareKey_eq_iff makeSortKey CTRRecord.id r1 r2 hNe

theorem sortRecords_sorted (rs : List CTRRecord) :
    isSortedBy ctrCompareRecord (sortRecords rs) = true :=
  mergeSort_sorted ctrCompareRecord ctrCompareRecord_asymm rs

theorem cmpBibSortKey_eq_iff (k1 k2 : BibSortKey) :
    cmpBibSortKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨g1, d1, s1, f1, i1⟩
  rcases k2 with ⟨g2, d2, s2, f2, i2⟩
  simp [cmpBibSortKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpNatTriple_eq_iff, cmpOptChar_eq_iff, ctrCompareKey_eq_iff, cmpCharList_eq_iff]

theorem cmpBibSortKey_asymm (k1 k2 : BibSortKey) :
    cmpBibSortKey k1 k2 = .lt ↔ cmpBibSortKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpNatTriple cmpNatTriple_eq_iff cmpNatTriple_asymm
      (lexOrd_cmp_asymm cmpOptChar cmpOptChar_eq_iff cmpOptChar_asymm
        (lexOrd_cmp_asymm ctrCompareKey ctrCompareKey_eq_iff ctrCompareKey_asymm
          (cmpCharList_asymm k1.recordIdChars k2.recordIdChars))))

theorem cmpBibSortKey_lt_irrefl (k : BibSortKey) : cmpBibSortKey k k ≠ .lt :=
  strict_lt_irrefl_of_eq_iff cmpBibSortKey cmpBibSortKey_eq_iff k

theorem cmpBibSortKey_lt_trans (k1 k2 k3 : BibSortKey) :
    cmpBibSortKey k1 k2 = .lt → cmpBibSortKey k2 k3 = .lt → cmpBibSortKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpNatTriple cmpNatTriple_eq_iff cmpNatTriple_trans
      (lexOrd_cmp_trans cmpOptChar cmpOptChar_eq_iff cmpOptChar_trans
        (lexOrd_cmp_trans ctrCompareKey ctrCompareKey_eq_iff ctrCompareKey_lt_trans
          (cmpCharList_trans k1.recordIdChars k2.recordIdChars k3.recordIdChars))))

theorem renderBibliographyFast_ordered_sorted
    (keyed : List (BibSortKey × Option Char × CTRRecord)) :
    isSortedBy (fun a b => cmpBibSortKey a.1 b.1)
      (mergeSort (fun a b => cmpBibSortKey a.1 b.1) keyed) = true :=
  mergeSort_sorted (fun a b => cmpBibSortKey a.1 b.1)
    (fun a b => cmpBibSortKey_asymm a.1 b.1) keyed

theorem renderBibliographyFast_sorted (idx : DocIndex) (listAll : Bool)
    (records : List CTRRecord) (forceAccessedWithDoi : Bool := false) :
    let keyed := (records.filter includeInBibliography).map fun r =>
      let suf := idx.suffixFor r.id
      (makeBibSortKey suf r, suf, r)
    let ordered := mergeSort (fun a b => cmpBibSortKey a.1 b.1) keyed
    isSortedBy (fun a b => cmpBibSortKey a.1 b.1) ordered = true ∧
    renderBibliographyFast idx listAll records forceAccessedWithDoi =
      ordered.map fun (_, suf, r) =>
        { recordId := r.id, content := renderReference listAll r suf forceAccessedWithDoi } := by
  exact ⟨renderBibliographyFast_ordered_sorted _, rfl⟩

end CampCite.CTR13.Proofs
