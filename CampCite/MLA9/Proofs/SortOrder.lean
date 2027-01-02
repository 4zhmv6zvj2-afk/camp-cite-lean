import CampCite.Core.OrderProofs
import CampCite.MLA9.Section
import CampCite.MLA9.Ch05_Sort

namespace CampCite.MLA9.Proofs

open CampCite.Core
open CampCite.MLA9
open CampCite.MLA9.Ch05_Authors

theorem parse_code_roundtrip (s : MLASection) (h : s.isUnsupported = false) :
    MLASection.parse s.code = some s := by
  cases s <;> simp [MLASection.isUnsupported, MLASection.code, MLASection.parse] at h ⊢

theorem parse_some_implies_code (raw : String) (s : MLASection)
    (h : MLASection.parse raw = some s) : s.code = raw := by
  unfold MLASection.parse at h
  split at h <;> cases h <;> rfl

theorem mlaCompareKey_eq_iff (k1 k2 : MLASortKey) :
    mlaCompareKey k1 k2 = .eq ↔ k1 = k2 := by
  rcases k1 with ⟨c1, t1, ct1, d1⟩
  rcases k2 with ⟨c2, t2, ct2, d2⟩
  simp [mlaCompareKey, lexOrd_eq_iff, cmpContributorSortKeyList_eq_iff,
    cmpCharList_eq_iff, cmpNatTriple_eq_iff]

theorem mlaCompareKey_asymm (k1 k2 : MLASortKey) :
    mlaCompareKey k1 k2 = .lt ↔ mlaCompareKey k2 k1 = .gt :=
  lexOrd_cmp_asymm cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff
    cmpContributorSortKeyList_asymm
    (lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
      (lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm
        (cmpNatTriple_asymm k1.dateKey k2.dateKey)))

theorem mlaCompareKey_lt_irrefl (k : MLASortKey) : mlaCompareKey k k ≠ .lt :=
  strict_lt_irrefl_of_eq_iff mlaCompareKey mlaCompareKey_eq_iff k

theorem mlaCompareKey_lt_trans (k1 k2 k3 : MLASortKey) :
    mlaCompareKey k1 k2 = .lt → mlaCompareKey k2 k3 = .lt → mlaCompareKey k1 k3 = .lt :=
  lexOrd_cmp_trans cmpContributorSortKeyList cmpContributorSortKeyList_eq_iff
    cmpContributorSortKeyList_trans
    (lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
      (lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans
        (cmpNatTriple_trans k1.dateKey k2.dateKey k3.dateKey)))

theorem mlaCompareRecord_eq_iff (r1 r2 : MLARecord) :
    mlaCompareRecord r1 r2 = .eq ↔ makeMLASortKey r1 = makeMLASortKey r2 ∧ r1.id = r2.id :=
  recordCmp_eq_iff mlaCompareKey mlaCompareKey_eq_iff makeMLASortKey MLARecord.id r1 r2

theorem mlaCompareRecord_asymm (r1 r2 : MLARecord) :
    mlaCompareRecord r1 r2 = .lt ↔ mlaCompareRecord r2 r1 = .gt :=
  recordCmp_asymm mlaCompareKey mlaCompareKey_eq_iff mlaCompareKey_asymm
    makeMLASortKey MLARecord.id r1 r2

theorem mlaCompareRecord_lt_irrefl (r : MLARecord) : mlaCompareRecord r r ≠ .lt :=
  recordCmp_lt_irrefl mlaCompareKey mlaCompareKey_eq_iff makeMLASortKey MLARecord.id r

theorem mlaCompareRecord_lt_trans (r1 r2 r3 : MLARecord) :
    mlaCompareRecord r1 r2 = .lt → mlaCompareRecord r2 r3 = .lt → mlaCompareRecord r1 r3 = .lt :=
  recordCmp_lt_trans mlaCompareKey mlaCompareKey_eq_iff mlaCompareKey_lt_trans
    makeMLASortKey MLARecord.id r1 r2 r3

theorem mlaCompareRecord_trichotomy (r1 r2 : MLARecord) (hNe : r1.id ≠ r2.id) :
    mlaCompareRecord r1 r2 = .lt ∨ mlaCompareRecord r1 r2 = .gt :=
  recordCmp_trichotomy mlaCompareKey mlaCompareKey_eq_iff makeMLASortKey MLARecord.id r1 r2 hNe

theorem mlaCompareKeyed_asymm (a b : MLASortKey × MLARecord) :
    mlaCompareKeyed a b = .lt ↔ mlaCompareKeyed b a = .gt :=
  recordCmp_asymm mlaCompareKey mlaCompareKey_eq_iff mlaCompareKey_asymm
    Prod.fst (fun p : MLASortKey × MLARecord => p.2.id) a b

private theorem isSortedBy_map_keyed :
    ∀ xs : List (MLASortKey × MLARecord),
      (∀ p ∈ xs, p.1 = makeMLASortKey p.2) →
      isSortedBy mlaCompareKeyed xs = true →
      isSortedBy mlaCompareRecord (xs.map Prod.snd) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p1 :: p2 :: rest, hKey, hSorted => by
    have h1 : p1.1 = makeMLASortKey p1.2 := hKey p1 (by simp)
    have h2 : p2.1 = makeMLASortKey p2.2 := hKey p2 (by simp)
    simp only [isSortedBy, Bool.and_eq_true] at hSorted
    simp only [List.map_cons, isSortedBy, Bool.and_eq_true, mlaCompareRecord]
    have hHead : (mlaCompareKeyed (makeMLASortKey p1.2, p1.2)
        (makeMLASortKey p2.2, p2.2) != .gt) = true := by
      rw [← h1, ← h2]
      exact hSorted.1
    exact ⟨hHead, isSortedBy_map_keyed (p2 :: rest)
      (fun q hq => hKey q (List.mem_cons_of_mem p1 hq)) hSorted.2⟩

theorem sortRecords_sorted (rs : List MLARecord) :
    isSortedBy mlaCompareRecord (sortRecords rs) = true := by
  unfold sortRecords
  apply isSortedBy_map_keyed
  . intro p hp
    rw [mem_mergeSort, List.mem_map] at hp
    rcases hp with ⟨r, _, rfl⟩
    rfl
  . exact mergeSort_sorted mlaCompareKeyed mlaCompareKeyed_asymm _

theorem sortRecords_perm (rs : List MLARecord) :
    List.Perm (sortRecords rs) rs := by
  have hId : (rs.map fun r => (makeMLASortKey r, r)).map Prod.snd = rs := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, ih]
  unfold sortRecords
  have hPerm := (mergeSort_perm mlaCompareKeyed (rs.map fun r => (makeMLASortKey r, r))).map Prod.snd
  rwa [hId] at hPerm

private theorem threeEmDashFlagsAux_map_fst (prev : Option MLAAuthorGroupKey)
    (rs : List MLARecord) :
    (threeEmDashFlagsAux prev rs).map Prod.fst = rs := by
  induction rs generalizing prev with
  | nil => rfl
  | cons r rest ih =>
    unfold threeEmDashFlagsAux
    cases effectiveAuthorKey r with
    | none => simp [ih none]
    | some k => simp [ih (some k)]

theorem threeEmDash_does_not_alter_order (rs : List MLARecord) :
    (applyThreeEmDashFlags rs).map Prod.fst = rs :=
  threeEmDashFlagsAux_map_fst none rs

theorem threeEmDash_preserves_length (rs : List MLARecord) :
    (applyThreeEmDashFlags rs).length = rs.length := by
  have h := congrArg List.length (threeEmDash_does_not_alter_order rs)
  simpa using h

theorem threeEmDash_resets_after_authorless (prev : Option MLAAuthorGroupKey)
    (a b : MLARecord) (rest : List MLARecord)
    (hNoAuth : effectiveAuthorKey a = none) :
    ∃ tail, threeEmDashFlagsAux prev (a :: b :: rest) = (a, false) :: (b, false) :: tail := by
  unfold threeEmDashFlagsAux
  rw [hNoAuth]
  dsimp only
  unfold threeEmDashFlagsAux
  cases effectiveAuthorKey b with
  | none => exact ⟨threeEmDashFlagsAux none rest, rfl⟩
  | some k => exact ⟨threeEmDashFlagsAux (some k) rest, rfl⟩

theorem threeEmDash_triggers_on_same_author_key (prev : Option MLAAuthorGroupKey)
    (a b : MLARecord) (rest : List MLARecord) (k : MLAAuthorGroupKey)
    (ha : effectiveAuthorKey a = some k) (hb : effectiveAuthorKey b = some k) :
    ∃ f1 tail, threeEmDashFlagsAux prev (a :: b :: rest) = (a, f1) :: (b, true) :: tail := by
  unfold threeEmDashFlagsAux
  rw [ha]
  dsimp only
  unfold threeEmDashFlagsAux
  rw [hb]
  simp

theorem mlaContributorSortKey_uses_givenName (p : Person)
    (hNotMono : p.isMononym = false) (hNotStatic : p.isStaticOrder = false) :
    (mlaContributorSortKey (.person p)).secondary =
      foldSortChars (personGivenOrInitials (normalizePersonMLA p)).chars := by
  unfold mlaContributorSortKey
  have hm : (normalizePersonMLA p).isMononym = false := hNotMono
  have hs : (normalizePersonMLA p).isStaticOrder = false := hNotStatic
  simp [hm, hs]

end CampCite.MLA9.Proofs
