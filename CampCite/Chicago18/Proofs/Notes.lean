import CampCite.Core.OrderProofs
import CampCite.Chicago18.Plan

namespace CampCite.Chicago18.Proofs

open CampCite.Core
open CampCite.Chicago18
open CampCite.Chicago18.Notes

theorem chicago_ad_notes_empty (doc : Chicago18Document) (hSys : doc.system = .authorDate) :
    (planDocument doc).notes = [] := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.chicagoSection.isRefused) = true
  . simp [hRef]
  . simp [hRef, hSys]

private theorem renderNotesGo_length (idx : ChicagoDocIndex) (t : BST (RecordId × Nat)) :
    ∀ (noteNum pos : Nat) (cs : List CitationCluster),
      (renderNotesGo idx t noteNum pos cs).length = cs.length
  | _, _, [] => rfl
  | noteNum, pos, _ :: cs => by
    simp [renderNotesGo, renderNotesGo_length idx t (noteNum + 1) _ cs]

private theorem renderSuperscriptClustersGo_length :
    ∀ (noteNum : Nat) (cs : List CitationCluster),
      (renderSuperscriptClustersGo noteNum cs).length = cs.length
  | _, [] => rfl
  | noteNum, _ :: cs => by
    simp [renderSuperscriptClustersGo, renderSuperscriptClustersGo_length (noteNum + 1) cs]

private theorem renderNotesGo_indexing (idx : ChicagoDocIndex) (t : BST (RecordId × Nat)) :
    ∀ (noteNum pos : Nat) (cs : List CitationCluster) (i : Nat) (hi : i < cs.length),
      let notes := renderNotesGo idx t noteNum pos cs
      (notes[i]'(by rw [renderNotesGo_length]; exact hi)).number = noteNum + i ∧
      (notes[i]'(by rw [renderNotesGo_length]; exact hi)).clusterId = cs[i].id
  | _, _, [], _, hi => by cases hi
  | noteNum, pos, c :: cs, 0, _ => by
    simp [renderNotesGo]
  | noteNum, pos, c :: cs, i + 1, hi => by
    have hi' : i < cs.length := Nat.lt_of_succ_lt_succ hi
    have ih := renderNotesGo_indexing idx t (noteNum + 1)
      (renderClusterItemsNote idx t pos c.items).2 cs i hi'
    refine ⟨?_, ?_⟩
    . simp only [renderNotesGo, List.getElem_cons_succ]
      have h1 := ih.1
      omega
    . simpa [renderNotesGo] using ih.2

theorem chicago_nb_notes_length_and_numbering (doc : Chicago18Document)
    (hSys : doc.system = .notesBib)
    (hNotRef : doc.records.any (fun r => r.chicagoSection.isRefused) = false) :
    (planDocument doc).notes.length = doc.clusters.length ∧
    (planDocument doc).renderedClusters.length = doc.clusters.length ∧
    ∀ (i : Nat) (hi : i < doc.clusters.length),
      let hLen : i < (planDocument doc).notes.length := by
        simpa [planDocument, hNotRef, hSys, renderNotesWithIndex, renderNotesGo_length] using hi
      ((planDocument doc).notes[i]'hLen).number = i + 1 ∧
      ((planDocument doc).notes[i]'hLen).clusterId = doc.clusters[i].id := by
  have hNotesLen : (planDocument doc).notes.length = doc.clusters.length := by
    simp [planDocument, hNotRef, hSys, renderNotesWithIndex, renderNotesGo_length]
  have hClustLen : (planDocument doc).renderedClusters.length = doc.clusters.length := by
    simp [planDocument, hNotRef, hSys, renderSuperscriptClusters, renderSuperscriptClustersGo_length]
  refine ⟨hNotesLen, hClustLen, ?_⟩
  intro i hi
  have hIdx := renderNotesGo_indexing (buildChicagoDocIndex .notesBib doc.records)
    (buildFirstPosTree doc.clusters) 1 0 doc.clusters i hi
  refine ⟨?_, ?_⟩
  . simp only [planDocument, hNotRef, Bool.false_eq_true, ↓reduceIte, hSys, renderNotesWithIndex]
    have h1 := hIdx.1
    omega
  . simp only [planDocument, hNotRef, Bool.false_eq_true, ↓reduceIte, hSys, renderNotesWithIndex]
    exact hIdx.2

theorem cmpIdPos_asymm (a b : RecordId × Nat) :
    cmpIdPos a b = .lt ↔ cmpIdPos b a = .gt :=
  lexOrd_cmp_asymm cmpCharList cmpCharList_eq_iff cmpCharList_asymm (cmpNat_asymm a.2 b.2)

theorem firstPosTree_lookup_sound (clusters : List CitationCluster)
    (rid : RecordId) (fp : Nat)
    (hFind : bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars)
      rid.chars (buildFirstPosTree clusters) = some (rid, fp)) :
    (rid, fp) ∈ collectCitedPositions clusters := by
  unfold buildFirstPosTree at hFind
  have ⟨hMem, _⟩ := bstFind_ofSorted_sound _ _ _ _ hFind
  exact (mem_mergeSort cmpIdPos (rid, fp) _).mp (mem_dedupFirstByKey_imp _ _ hMem)

private theorem isSortedBy_cmpIdPos_le_all :
    ∀ (x : RecordId × Nat) (xs : List (RecordId × Nat)),
      isSortedBy cmpIdPos (x :: xs) = true →
      ∀ y ∈ xs, cmpIdPos x y ≠ .gt
  | _, [], _, _, hy => by simp at hy
  | x, x2 :: xs2, hSort, y, hy => by
    simp only [isSortedBy, Bool.and_eq_true, bne_iff_ne, ne_eq] at hSort
    have hEq : ∀ a b : RecordId × Nat, cmpIdPos a b = .eq ↔ a = b := fun a b => by
      rcases a with ⟨r1, n1⟩; rcases b with ⟨r2, n2⟩
      simp only [cmpIdPos, lexOrd_eq_iff, cmpCharList_eq_iff, cmpNat_eq_iff, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨cleanText_eq_of_chars h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨congrArg CleanText.chars h1, h2⟩⟩
    have hTrans : ∀ a b c : RecordId × Nat, cmpIdPos a b = .lt → cmpIdPos b c = .lt → cmpIdPos a c = .lt :=
      fun a b c => lexOrd_cmp_trans cmpCharList cmpCharList_eq_iff cmpCharList_trans (cmpNat_trans a.2 b.2 c.2)
    rcases List.mem_cons.mp hy with rfl | hy'
    . exact hSort.1
    . exact le_trans_of_strict cmpIdPos hEq hTrans hSort.1
        (isSortedBy_cmpIdPos_le_all x2 xs2 hSort.2 y hy')

private theorem mem_dedupGo_imp (prev : List Char) :
    ∀ (xs : List (RecordId × Nat)) {z : RecordId × Nat},
      z ∈ dedupFirstByKeyGo (fun p => p.1.chars) prev xs → z ∈ xs
  | [], _, hz => by simp [dedupFirstByKeyGo] at hz
  | y :: ys, z, hz => by
    unfold dedupFirstByKeyGo at hz; dsimp only at hz
    split at hz
    . exact List.mem_cons_of_mem y (mem_dedupGo_imp prev ys hz)
    . rcases List.mem_cons.mp hz with rfl | hz'
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem y (mem_dedupGo_imp y.1.chars ys hz')

private theorem dedupGo_ne_prev :
    ∀ (prev : List Char) (xs : List (RecordId × Nat)),
      isSortedBy cmpIdPos xs = true →
      (∀ z ∈ xs, cmpCharList prev z.1.chars ≠ .gt) →
      ∀ q ∈ dedupFirstByKeyGo (fun r : RecordId × Nat => r.1.chars) prev xs,
        q.1.chars ≠ prev
  | _, [], _, _, _, hq => by simp [dedupFirstByKeyGo] at hq
  | prev, u :: us, hSort, hPrev, q, hq => by
    unfold dedupFirstByKeyGo at hq; dsimp only at hq
    have hPrevU := hPrev u List.mem_cons_self
    have hPrevUs : ∀ z ∈ us, cmpCharList prev z.1.chars ≠ .gt :=
      fun z hz => hPrev z (List.mem_cons_of_mem u hz)
    have hSortUs : isSortedBy cmpIdPos us = true := by
      cases us with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hSort).2
    by_cases hu : (u.1.chars == prev) = true
    . simp only [hu, ↓reduceIte] at hq
      exact dedupGo_ne_prev prev us hSortUs hPrevUs q hq
    . simp only [hu, Bool.false_eq_true, ↓reduceIte] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      . exact fun h => hu (beq_iff_eq.mpr h)
      . have hInUs := mem_dedupGo_imp u.1.chars us hq'
        have hULt : cmpCharList prev u.1.chars = .lt := by
          cases hc : cmpCharList prev u.1.chars with
          | lt => rfl
          | gt => exact False.elim (hPrevU hc)
          | eq => exact False.elim (hu (beq_iff_eq.mpr ((cmpCharList_eq_iff _ _).mp hc).symm))
        have hULeQ : cmpCharList u.1.chars q.1.chars ≠ .gt := by
          have hLe := isSortedBy_cmpIdPos_le_all u us hSort q hInUs
          intro hgt; apply hLe; simp [cmpIdPos, hgt, Core.lexOrd]
        have hLt := lt_of_lt_of_le_strict cmpCharList cmpCharList_eq_iff cmpCharList_trans hULt hULeQ
        intro hqp; rw [hqp, (cmpCharList_eq_iff _ _).mpr rfl] at hLt; cases hLt

private theorem le_of_cmpIdPos_not_gt (rid : RecordId) (fp p : Nat)
    (h : cmpIdPos (rid, fp) (rid, p) ≠ .gt) : fp ≤ p := by
  have hNatLe : cmpNat fp p ≠ .gt := by
    intro hgt; apply h
    simp [cmpIdPos, (cmpCharList_eq_iff _ _).mpr rfl, Core.lexOrd, hgt]
  exact Nat.le_of_not_gt fun hLt => hNatLe ((cmpNat_gt_iff fp p).mpr hLt)

private theorem dedupFirstByKeyGo_min_pos :
    ∀ (prev : List Char) (xs : List (RecordId × Nat)),
      isSortedBy cmpIdPos xs = true →
      (∀ z ∈ xs, cmpCharList prev z.1.chars ≠ .gt) →
      ∀ (rid : RecordId) (fp p : Nat),
        (rid, fp) ∈ dedupFirstByKeyGo (fun q => q.1.chars) prev xs →
        (rid, p) ∈ xs →
        fp ≤ p
  | _, [], _, _, _, _, _, hMem, _ => by simp [dedupFirstByKeyGo] at hMem
  | prev, y :: ys, hSort, hPrev, rid, fp, p, hMem, hIn => by
    unfold dedupFirstByKeyGo at hMem; dsimp only at hMem
    have hTailSort : isSortedBy cmpIdPos ys = true := by
      cases ys with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hSort).2
    by_cases hEq : (y.1.chars == prev) = true
    . simp only [hEq, ↓reduceIte] at hMem
      have hTailPrev : ∀ z ∈ ys, cmpCharList prev z.1.chars ≠ .gt :=
        fun z hz => hPrev z (List.mem_cons_of_mem y hz)
      have hNePrev : rid.chars ≠ prev := dedupGo_ne_prev prev ys hTailSort hTailPrev (rid, fp) hMem
      rcases List.mem_cons.mp hIn with hY | hInYs
      . have hCharEq : rid.chars = y.1.chars := congrArg (fun q : RecordId × Nat => q.1.chars) hY
        exact False.elim (hNePrev (hCharEq.trans (beq_iff_eq.mp hEq)))
      . exact dedupFirstByKeyGo_min_pos prev ys hTailSort hTailPrev rid fp p hMem hInYs
    . simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMem
      have hTailPrev : ∀ z ∈ ys, cmpCharList y.1.chars z.1.chars ≠ .gt := fun z hz hgt => by
        have hLe := isSortedBy_cmpIdPos_le_all y ys hSort z hz
        apply hLe; simp [cmpIdPos, hgt, Core.lexOrd]
      rcases List.mem_cons.mp hMem with hHead | hTail
      . rcases hHead with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp hIn with hSelf | hInYs
        . cases hSelf; exact Nat.le_refl _
        . exact le_of_cmpIdPos_not_gt rid fp p (isSortedBy_cmpIdPos_le_all (rid, fp) ys hSort (rid, p) hInYs)
      . rcases List.mem_cons.mp hIn with hY | hInYs
        . have hNeY := dedupGo_ne_prev y.1.chars ys hTailSort hTailPrev (rid, fp) hTail
          have hCharEq : rid.chars = y.1.chars := congrArg (fun q : RecordId × Nat => q.1.chars) hY
          exact False.elim (hNeY hCharEq)
        . exact dedupFirstByKeyGo_min_pos y.1.chars ys hTailSort hTailPrev rid fp p hTail hInYs

theorem firstPosTree_lookup_min (clusters : List CitationCluster)
    (rid : RecordId) (fp p : Nat)
    (hFind : bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars)
      rid.chars (buildFirstPosTree clusters) = some (rid, fp))
    (hMem : (rid, p) ∈ collectCitedPositions clusters) :
    fp ≤ p := by
  unfold buildFirstPosTree at hFind
  have ⟨hInDedup, _⟩ := bstFind_ofSorted_sound _ _ _ _ hFind
  have hSort : isSortedBy cmpIdPos (mergeSort cmpIdPos (collectCitedPositions clusters)) = true :=
    mergeSort_sorted cmpIdPos cmpIdPos_asymm (collectCitedPositions clusters)
  have hInSorted : (rid, p) ∈ mergeSort cmpIdPos (collectCitedPositions clusters) :=
    (mem_mergeSort cmpIdPos (rid, p) _).mpr hMem
  generalize hEqS : mergeSort cmpIdPos (collectCitedPositions clusters) = sorted at hInDedup hSort hInSorted
  cases sorted with
  | nil => simp at hInSorted
  | cons x xs =>
    simp only [dedupFirstByKey, List.mem_cons] at hInDedup
    rcases hInDedup with hHead | hTail
    . rcases hHead with ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hInSorted with hSelf | hInXs
      . cases hSelf; exact Nat.le_refl _
      . exact le_of_cmpIdPos_not_gt rid fp p (isSortedBy_cmpIdPos_le_all (rid, fp) xs hSort (rid, p) hInXs)
    . have hTailSort : isSortedBy cmpIdPos xs = true := by
        cases xs with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hSort).2
      have hTailPrev : ∀ z ∈ xs, cmpCharList x.1.chars z.1.chars ≠ .gt := fun z hz hgt => by
        have hLe := isSortedBy_cmpIdPos_le_all x xs hSort z hz
        apply hLe; simp [cmpIdPos, hgt, Core.lexOrd]
      rcases List.mem_cons.mp hInSorted with hX | hInXs
      . have hNeX := dedupGo_ne_prev x.1.chars xs hTailSort hTailPrev (rid, fp) hTail
        have hCharEq : rid.chars = x.1.chars := congrArg (fun q : RecordId × Nat => q.1.chars) hX
        exact False.elim (hNeX hCharEq)
      . exact dedupFirstByKeyGo_min_pos x.1.chars xs hTailSort hTailPrev rid fp p hTail hInXs

end CampCite.Chicago18.Proofs
