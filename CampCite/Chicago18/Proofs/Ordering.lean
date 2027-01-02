import CampCite.Core.OrderProofs
import CampCite.Chicago18.Ch13_Ordering

namespace CampCite.Chicago18.Proofs

open CampCite.Core
open CampCite.Chicago18

theorem section_parse_code_roundtrip (s : Chicago18Section)
    (h : s.isUnsupported = false) : Chicago18Section.parse s.code = some s := by
  cases s <;> simp_all [Chicago18Section.isUnsupported, Chicago18Section.code, Chicago18Section.parse]

theorem system_parse_code_roundtrip (sys : ChicagoSystem) :
    ChicagoSystem.parse sys.code = some sys := by
  cases sys <;> rfl

theorem cmpChicagoDateSortKey_eq_iff (a b : ChicagoDateSortKey) :
    cmpChicagoDateSortKey a b = .eq ↔ a = b := by
  rcases a with ⟨g1, y1, m1, d1, e1⟩
  rcases b with ⟨g2, y2, m2, d2, e2⟩
  simp [cmpChicagoDateSortKey, lexOrd_eq_iff, cmpNat_eq_iff]

theorem cmpChicagoDateSortKey_asymm (a b : ChicagoDateSortKey) :
    cmpChicagoDateSortKey a b = .lt ↔ cmpChicagoDateSortKey b a = .gt :=
  lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
    (lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
      (lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
        (lexOrd_cmp_asymm cmpNat cmpNat_eq_iff cmpNat_asymm
          (cmpNat_asymm a.endYear b.endYear))))

theorem cmpChicagoDateSortKey_trans (a b c : ChicagoDateSortKey) :
    cmpChicagoDateSortKey a b = .lt → cmpChicagoDateSortKey b c = .lt →
    cmpChicagoDateSortKey a c = .lt :=
  lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
    (lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
      (lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
        (lexOrd_cmp_trans cmpNat cmpNat_eq_iff cmpNat_trans
          (cmpNat_trans a.endYear b.endYear c.endYear))))

theorem chicagoCompareKey_eq_iff (k1 k2 : ChicagoSortKey) :
    chicagoCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, d1, t1⟩
  rcases k2 with ⟨c2, d2, t2⟩
  simp [chicagoCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpChicagoDateSortKey_eq_iff, cmpCharList_eq_iff]

theorem chicagoCompareKey_asymm (k1 k2 : ChicagoSortKey) :
    chicagoCompareKey k1 k2 = .lt ↔ chicagoCompareKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff
    cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpChicagoDateSortKey cmpChicagoDateSortKey_eq_iff
      cmpChicagoDateSortKey_asymm
      (cmpCharList_asymm k1.titleKey k2.titleKey))

theorem chicagoCompareKey_trans (k1 k2 k3 : ChicagoSortKey) :
    chicagoCompareKey k1 k2 = .lt → chicagoCompareKey k2 k3 = .lt →
    chicagoCompareKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff
    cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpChicagoDateSortKey cmpChicagoDateSortKey_eq_iff
      cmpChicagoDateSortKey_trans
      (cmpCharList_trans k1.titleKey k2.titleKey k3.titleKey))

theorem chicagoCompareRecord_asymm (r1 r2 : Chicago18Record) :
    chicagoCompareRecord r1 r2 = .lt ↔ chicagoCompareRecord r2 r1 = .gt :=
  recordCmp_asymm chicagoCompareKey chicagoCompareKey_eq_iff chicagoCompareKey_asymm
    makeChicagoSortKey Chicago18Record.id r1 r2

theorem chicagoCompareRecord_irrefl (r : Chicago18Record) :
    chicagoCompareRecord r r ≠ .lt :=
  recordCmp_lt_irrefl chicagoCompareKey chicagoCompareKey_eq_iff
    makeChicagoSortKey Chicago18Record.id r

theorem chicagoCompareRecord_trans (r1 r2 r3 : Chicago18Record) :
    chicagoCompareRecord r1 r2 = .lt → chicagoCompareRecord r2 r3 = .lt →
    chicagoCompareRecord r1 r3 = .lt :=
  recordCmp_lt_trans chicagoCompareKey chicagoCompareKey_eq_iff chicagoCompareKey_trans
    makeChicagoSortKey Chicago18Record.id r1 r2 r3

theorem chicagoCompareRecord_trichotomy (r1 r2 : Chicago18Record) (hNe : r1.id ≠ r2.id) :
    chicagoCompareRecord r1 r2 = .lt ∨ chicagoCompareRecord r1 r2 = .gt :=
  recordCmp_trichotomy chicagoCompareKey chicagoCompareKey_eq_iff
    makeChicagoSortKey Chicago18Record.id r1 r2 hNe

theorem chicagoCompareKeyed_asymm (a b : ChicagoSortKey × Chicago18Record) :
    chicagoCompareKeyed a b = .lt ↔ chicagoCompareKeyed b a = .gt :=
  recordCmp_asymm chicagoCompareKey chicagoCompareKey_eq_iff chicagoCompareKey_asymm
    Prod.fst (fun p : ChicagoSortKey × Chicago18Record => p.2.id) a b

private theorem isSortedBy_map_keyed :
    ∀ xs : List (ChicagoSortKey × Chicago18Record),
      (∀ p ∈ xs, p.1 = makeChicagoSortKey p.2) →
      isSortedBy chicagoCompareKeyed xs = true →
      isSortedBy chicagoCompareRecord (xs.map Prod.snd) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p1 :: p2 :: rest, hKey, hSorted => by
    have h1 : p1.1 = makeChicagoSortKey p1.2 := hKey p1 (by simp)
    have h2 : p2.1 = makeChicagoSortKey p2.2 := hKey p2 (by simp)
    simp only [isSortedBy, Bool.and_eq_true] at hSorted
    simp only [List.map_cons, isSortedBy, Bool.and_eq_true, chicagoCompareRecord]
    have hHead : (chicagoCompareKeyed (makeChicagoSortKey p1.2, p1.2)
        (makeChicagoSortKey p2.2, p2.2) != .gt) = true := by
      rw [← h1, ← h2]
      exact hSorted.1
    exact ⟨hHead, isSortedBy_map_keyed (p2 :: rest)
      (fun q hq => hKey q (List.mem_cons_of_mem p1 hq)) hSorted.2⟩

theorem sortRecords_sorted (rs : List Chicago18Record) :
    isSortedBy chicagoCompareRecord (sortRecords rs) = true := by
  unfold sortRecords
  apply isSortedBy_map_keyed
  . intro p hp
    rw [mem_mergeSort, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩
    rfl
  . exact mergeSort_sorted chicagoCompareKeyed chicagoCompareKeyed_asymm _

theorem sortRecords_perm (rs : List Chicago18Record) :
    List.Perm (sortRecords rs) rs := by
  unfold sortRecords
  have hMap := (mergeSort_perm chicagoCompareKeyed (rs.map fun r => (makeChicagoSortKey r, r))).map Prod.snd
  simpa [List.map_map, Function.comp_def] using hMap

theorem notesBib_never_has_year_suffix (records : List Chicago18Record) (rid : RecordId) :
    (buildChicagoDocIndex .notesBib records).suffixFor rid = none := rfl

end CampCite.Chicago18.Proofs
