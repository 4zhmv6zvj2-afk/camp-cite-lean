import CampCite.Core.BST
import CampCite.Core.Document

namespace CampCite.Core

def suffixChar (idx : Nat) : Char :=
  match idx with
  | 0 => 'a' | 1 => 'b' | 2 => 'c' | 3 => 'd' | 4 => 'e' | 5 => 'f'
  | 6 => 'g' | 7 => 'h' | 8 => 'i' | 9 => 'j' | 10 => 'k' | 11 => 'l'
  | 12 => 'm' | 13 => 'n' | 14 => 'o' | 15 => 'p' | 16 => 'q' | 17 => 'r'
  | 18 => 's' | 19 => 't' | 20 => 'u' | 21 => 'v' | 22 => 'w' | 23 => 'x'
  | 24 => 'y' | _ => 'z'

def suffixChar? (idx : Nat) : Option Char :=
  if idx < 26 then some (suffixChar idx) else none

private theorem suffixChar_toNat (i : Nat) (h : i < 26) :
    (suffixChar i).toNat = 'a'.toNat + i := by
  match i, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl | 24, _ => rfl
  | 25, _ => rfl
  | n + 26, h => omega

theorem coreSuffixChar_injective (i j : Nat) (hi : i < 26) (hj : j < 26)
    (hEq : suffixChar i = suffixChar j) : i = j := by
  have hNat : (suffixChar i).toNat = (suffixChar j).toNat := congrArg Char.toNat hEq
  rw [suffixChar_toNat i hi, suffixChar_toNat j hj] at hNat
  omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hInj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hNd => by
    simp only [List.map_cons, List.nodup_cons] at hNd ⊢
    refine ⟨?_, nodup_map_of_inj hInj hNd.2⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact hNd.1 ((hInj y x hfy) ▸ hy)

theorem nodup_eq_of_map_eq {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).Nodup →
      ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hNd, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    . rfl
    . exact False.elim (hNd.1 (heq ▸ List.mem_map.mpr ⟨b, hb', rfl⟩))
    . exact False.elim (hNd.1 (heq.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩))
    . exact nodup_eq_of_map_eq f xs hNd.2 ha' hb' heq

theorem nodup_map_chars {α : Type} (idOf : α → RecordId) (xs : List α)
    (hNd : (xs.map idOf).Nodup) : (xs.map fun a => (idOf a).chars).Nodup := by
  have hEq : (xs.map fun a => (idOf a).chars) = (xs.map idOf).map CleanText.chars := by
    simp [List.map_map, Function.comp_def]
  rw [hEq]
  exact nodup_map_of_inj (fun _ _ h => cleanText_eq_of_chars h) hNd

theorem filter_length_eq_by_id {α β : Type} (idA : α → RecordId) (idB : β → RecordId)
    (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool)
    (hXNd : (xs.map idA).Nodup) (hYNd : (ys.map idB).Nodup)
    (hFwd : ∀ a ∈ xs, p a = true → ∃ b ∈ ys, q b = true ∧ idB b = idA a)
    (hBwd : ∀ b ∈ ys, q b = true → ∃ a ∈ xs, p a = true ∧ idA a = idB b) :
    (xs.filter p).length = (ys.filter q).length := by
  let lIds := (xs.filter p).map idA
  let rIds := (ys.filter q).map idB
  have hLNd : lIds.Nodup := ((List.filter_sublist (l := xs)).map idA).nodup hXNd
  have hRNd : rIds.Nodup := ((List.filter_sublist (l := ys)).map idB).nodup hYNd
  have hMem : ∀ rid, rid ∈ lIds ↔ rid ∈ rIds := fun rid => by
    constructor
    . intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨haX, hpa⟩ := List.mem_filter.mp ha
      obtain ⟨b, hbY, hqb, hid⟩ := hFwd a haX hpa
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbY, hqb⟩, hid⟩
    . intro h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨hbY, hqb⟩ := List.mem_filter.mp hb
      obtain ⟨a, haX, hpa, hid⟩ := hBwd b hbY hqb
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨haX, hpa⟩, hid⟩
  have hPerm : List.Perm lIds rIds := (List.perm_ext_iff_of_nodup hLNd hRNd).mpr hMem
  simpa [lIds, rIds] using hPerm.length_eq

def dedupFirstByKeyGo {α κ : Type} [BEq κ] (keyOf : α → κ) (prev : κ) : List α → List α
  | [] => []
  | y :: ys =>
    let ky := keyOf y
    if ky == prev then dedupFirstByKeyGo keyOf prev ys
    else y :: dedupFirstByKeyGo keyOf ky ys

def dedupFirstByKey {α κ : Type} [BEq κ] (keyOf : α → κ) : List α → List α
  | [] => []
  | x :: xs => x :: dedupFirstByKeyGo keyOf (keyOf x) xs

private theorem dedupFirstByKeyGo_eq_self_of_nodup {α κ : Type} [BEq κ] [LawfulBEq κ]
    (keyOf : α → κ) :
    ∀ (prev : κ) (xs : List α),
      prev ∉ xs.map keyOf → (xs.map keyOf).Nodup → dedupFirstByKeyGo keyOf prev xs = xs
  | _, [], _, _ => rfl
  | prev, y :: ys, hNotMem, hNd => by
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    simp only [List.map_cons, List.nodup_cons] at hNd
    unfold dedupFirstByKeyGo
    have hNe : (keyOf y == prev) = false := beq_false_of_ne (Ne.symm hNotMem.1)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [dedupFirstByKeyGo_eq_self_of_nodup keyOf (keyOf y) ys hNd.1 hNd.2]

theorem dedupFirstByKey_eq_self_of_nodup {α κ : Type} [BEq κ] [LawfulBEq κ]
    (keyOf : α → κ) :
    ∀ xs : List α, (xs.map keyOf).Nodup → dedupFirstByKey keyOf xs = xs
  | [], _ => rfl
  | x :: xs, hNd => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp [dedupFirstByKey, dedupFirstByKeyGo_eq_self_of_nodup keyOf (keyOf x) xs hNd.1 hNd.2]

private theorem mem_dedupFirstByKeyGo_imp {α κ : Type} [BEq κ] (keyOf : α → κ) :
    ∀ (prev : κ) (xs : List α) {z : α}, z ∈ dedupFirstByKeyGo keyOf prev xs → z ∈ xs
  | _, [], _, hz => by simp [dedupFirstByKeyGo] at hz
  | prev, y :: ys, z, hz => by
    unfold dedupFirstByKeyGo at hz
    dsimp only at hz
    split at hz
    . exact List.mem_cons_of_mem y (mem_dedupFirstByKeyGo_imp keyOf prev ys hz)
    . rcases List.mem_cons.mp hz with rfl | hz'
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem y (mem_dedupFirstByKeyGo_imp keyOf (keyOf y) ys hz')

theorem mem_dedupFirstByKey_imp {α κ : Type} [BEq κ] (keyOf : α → κ)
    (xs : List α) {z : α} (hz : z ∈ dedupFirstByKey keyOf xs) : z ∈ xs := by
  cases xs with
  | nil => simp [dedupFirstByKey] at hz
  | cons x xs =>
    rcases List.mem_cons.mp hz with rfl | hz'
    . exact List.mem_cons_self
    . exact List.mem_cons_of_mem x (mem_dedupFirstByKeyGo_imp keyOf (keyOf x) xs hz')

def collectAdjacentDups {α : Type} [BEq α] : List α → List α
  | [] | [_] => []
  | a :: b :: rest =>
    if a == b then a :: collectAdjacentDups (b :: rest)
    else collectAdjacentDups (b :: rest)

theorem collectAdjacentDups_eq_nil_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, xs.Nodup → collectAdjacentDups xs = []
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hNd => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hNd
    unfold collectAdjacentDups
    have hNe : (a == b) = false := beq_false_of_ne hNd.1.1
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact collectAdjacentDups_eq_nil_of_nodup (b :: rest) (List.nodup_cons.mpr hNd.2)

theorem recordMap_lookup_complete {α : Type} (pairs : List (RecordId × α))
    (hNd : (pairs.map Prod.fst).Nodup) (rid : RecordId) (v : α) (hm : (rid, v) ∈ pairs) :
    (bstFind (fun k (e : RecordId × α) => cmpCharList k e.1.chars) rid.chars
      (bstOfSorted (dedupFirstByKey (fun p => p.1.chars)
        (mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs)))).map Prod.snd = some v := by
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  have hCharsNd : (sorted.map (fun p => p.1.chars)).Nodup :=
    ((mergeSort_perm _ pairs).map (fun p => p.1.chars)).nodup_iff.mpr (nodup_map_chars Prod.fst pairs hNd)
  rw [dedupFirstByKey_eq_self_of_nodup (fun p => p.1.chars) sorted hCharsNd]
  have hSort := mergeSort_sorted (fun a b : RecordId × α => cmpCharList a.1.chars b.1.chars)
    (fun a b => cmpCharList_asymm a.1.chars b.1.chars) pairs
  have hInSorted : (rid, v) ∈ sorted := (mem_mergeSort _ _ _).mpr hm
  have hSortedFstNd : (sorted.map Prod.fst).Nodup :=
    ((mergeSort_perm _ pairs).map Prod.fst).nodup_iff.mpr hNd
  have hFind := bstFind_ofSorted_key_some cmpCharList (fun p : RecordId × α => p.1.chars)
    cmpCharList_eq_iff cmpCharList_asymm cmpCharList_trans sorted hSort (rid, v) hInSorted
    (fun w hw hch => nodup_eq_of_map_eq Prod.fst sorted hSortedFstNd hw hInSorted (cleanText_eq_of_chars hch))
  simp [hFind]

def assignGroupSuffixesGo {α : Type} (idOf : α → RecordId) (i : Nat) :
    List α → List (RecordId × Option Char)
  | [] => []
  | it :: rest => (idOf it, suffixChar? i) :: assignGroupSuffixesGo idOf (i + 1) rest

def assignGroupSuffixesBy {α : Type} (idOf : α → RecordId) (grp : List α) :
    List (RecordId × Option Char) × List RecordId :=
  if grp.length <= 1 then
    (grp.map fun it => (idOf it, none), [])
  else
    let assigned := assignGroupSuffixesGo idOf 0 grp
    let overflow := if grp.length > 26 then grp.take 1 |>.map idOf else []
    (assigned, overflow)

def collectSuffixRuns {α κ : Type} [BEq κ] (keyOf : α → κ) (idOf : α → RecordId)
    (k : κ) (acc : List α) : List α → List (RecordId × Option Char) × List RecordId
  | [] => assignGroupSuffixesBy idOf acc.reverse
  | y :: ys =>
    if keyOf y == k then
      collectSuffixRuns keyOf idOf k (y :: acc) ys
    else
      let (s1, o1) := assignGroupSuffixesBy idOf acc.reverse
      let (s2, o2) := collectSuffixRuns keyOf idOf (keyOf y) [y] ys
      (s1 ++ s2, o1 ++ o2)

def splitAndAssignGroupsBy {α κ : Type} [BEq κ] (keyOf : α → κ) (idOf : α → RecordId) :
    List α → List (RecordId × Option Char) × List RecordId
  | [] => ([], [])
  | x :: xs => collectSuffixRuns keyOf idOf (keyOf x) [x] xs

def buildSuffixMapBy {α κ : Type} [BEq κ] (keyOf : α → κ) (idOf : α → RecordId)
    (items : List α) : BST (RecordId × Option Char) × List RecordId :=
  let (suffixPairs, overflowIds) := splitAndAssignGroupsBy keyOf idOf items
  let sortedSuffixes := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) suffixPairs
  (bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sortedSuffixes), overflowIds)

end CampCite.Core