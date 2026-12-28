import CampCite.Export.Json

namespace CampCite.Export.Proofs

open CampCite.Export

private theorem digitVal_decDigit (d : Nat) (hd : d < 10) :
    digitVal (decDigit d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d' + 10 => omega

private def foldNatDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs =>
    match digitVal c with
    | some d => foldNatDigits (acc * 10 + d) cs
    | none => acc

def allDigits (ds : List Char) : Bool :=
  ds.all (fun c => (digitVal c).isSome)

def noLeadingDigit : List Char → Prop
  | [] => True
  | c :: _ => digitVal c = none

private theorem parseNatDigits_allDigits_append (ds rest : List Char) (acc count : Nat)
    (hDig : allDigits ds = true) (hMax : count + ds.length <= maxIntDigits) :
    parseNatDigits (ds ++ rest) acc count =
      parseNatDigits rest (foldNatDigits acc ds) (count + ds.length) := by
  induction ds generalizing acc count with
  | nil => simp [foldNatDigits]
  | cons c cs ih =>
    simp only [allDigits, List.all_cons, Bool.and_eq_true] at hDig
    have hNotGe : ¬(count >= maxIntDigits) := by simp only [List.length_cons] at hMax; omega
    have hMax' : count + 1 + cs.length <= maxIntDigits := by simp only [List.length_cons] at hMax; omega
    cases hd : digitVal c with
    | none => simp [hd] at hDig
    | some d =>
      simp only [List.cons_append, parseNatDigits, foldNatDigits, hd, hNotGe, ↓reduceIte, List.length_cons]
      rw [ih (acc * 10 + d) (count + 1) hDig.2 hMax']
      have hAdd : count + 1 + cs.length = count + (cs.length + 1) := by omega
      rw [hAdd]

private theorem foldNatDigits_append (xs ys : List Char) (acc : Nat)
    (hDig : allDigits xs = true) :
    foldNatDigits acc (xs ++ ys) = foldNatDigits (foldNatDigits acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [allDigits, List.all_cons, Bool.and_eq_true] at hDig
    cases hd : digitVal c with
    | none => simp [hd] at hDig
    | some d =>
      simp only [List.cons_append, foldNatDigits, hd]
      exact ih (acc * 10 + d) hDig.2

theorem natToDigitsCore_props (n : Nat) :
    allDigits (natToDigitsCore n) = true ∧
    (natToDigitsCore n).length >= 1 ∧
    foldNatDigits 0 (natToDigitsCore n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDigitsCore
    by_cases hlt : n < 10
    . simp only [hlt, ↓reduceDIte]
      have hd := digitVal_decDigit n hlt
      refine ⟨by simp [allDigits, hd], by simp, by simp [foldNatDigits, hd]⟩
    . simp only [hlt, ↓reduceDIte]
      have hDivLt : n / 10 < n := by omega
      have ⟨hDig1, hLen1, hFold1⟩ := ih (n / 10) hDivLt
      have hd := digitVal_decDigit (n % 10) (by omega)
      refine ⟨?_, ?_, ?_⟩
      . simp only [allDigits, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at hDig1 ⊢
        simp [hDig1, hd]
      . simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      . rw [foldNatDigits_append _ _ 0 hDig1, hFold1]
        simp only [foldNatDigits, hd]
        omega

theorem parseNatDigits_natToDigitsCore (n : Nat) (rest : List Char)
    (hRest : noLeadingDigit rest) (hCap : (natToDigitsCore n).length <= maxIntDigits) :
    parseNatDigits (natToDigitsCore n ++ rest) 0 0 = .ok (n, rest) := by
  have ⟨hDig, hLen, hFold⟩ := natToDigitsCore_props n
  rw [parseNatDigits_allDigits_append _ _ 0 0 hDig (by omega), hFold]
  have hNeNil : natToDigitsCore n ≠ [] := by
    intro h; rw [h] at hLen; simp at hLen
  cases rest with
  | nil => simp [parseNatDigits, hNeNil]
  | cons c cs =>
    simp only [noLeadingDigit] at hRest
    simp [parseNatDigits, hRest, hNeNil]

private theorem natToDigitsCore_head_ne_zero (n : Nat) (hPos : n > 0) :
    ∀ c cs, natToDigitsCore n = c :: cs → c ≠ '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c cs hEq
    unfold natToDigitsCore at hEq
    by_cases hlt : n < 10
    . simp only [hlt, ↓reduceDIte] at hEq
      cases hEq
      match n with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
      | 0 => omega
      | k + 10 => omega
    . simp only [hlt, ↓reduceDIte] at hEq
      have hDivPos : n / 10 > 0 := by omega
      have hDivLt : n / 10 < n := by omega
      have ⟨_, hLen1, _⟩ := natToDigitsCore_props (n / 10)
      cases hPre : natToDigitsCore (n / 10) with
      | nil => simp [hPre] at hLen1
      | cons a as =>
        rw [hPre, List.cons_append] at hEq
        cases hEq
        exact ih (n / 10) hDivLt hDivPos c as hPre

theorem parseNat_natToDigitsCore (n : Nat) (rest : List Char)
    (hRest : noLeadingDigit rest) (hCap : (natToDigitsCore n).length <= maxIntDigits) :
    parseNat (natToDigitsCore n ++ rest) = .ok (n, rest) := by
  cases n with
  | zero =>
    have hZero : natToDigitsCore 0 = ['0'] := by unfold natToDigitsCore; simp [decDigit]
    rw [hZero]
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [noLeadingDigit] at hRest
      simp [parseNat, hRest]
  | succ k =>
    have ⟨_, hLen, _⟩ := natToDigitsCore_props (k + 1)
    cases hList : natToDigitsCore (k + 1) with
    | nil => simp [hList] at hLen
    | cons c cs =>
      have hNe0 : c ≠ '0' := natToDigitsCore_head_ne_zero (k + 1) (by omega) c cs hList
      have hParse := parseNatDigits_natToDigitsCore (k + 1) rest hRest hCap
      rw [hList] at hParse
      have hEq : parseNat ((c :: cs) ++ rest) = parseNatDigits ((c :: cs) ++ rest) 0 0 := by
        simp only [List.cons_append]
        cases cs ++ rest with
        | nil =>
          unfold parseNat
          split
          . rename_i _ _ heq; cases heq
          . rename_i heq; cases heq; exact absurd rfl hNe0
          . rfl
        | cons d ds =>
          unfold parseNat
          split
          . rename_i _ _ heq; cases heq; exact absurd rfl hNe0
          . rename_i heq; cases heq
          . rfl
      rw [hEq, hParse]

theorem printJsonChars_head_props (v : JsonVal) :
    ∃ c cs, printJsonChars v = c :: cs ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' := by
  cases v with
  | jnull => exact ⟨'n', ['u', 'l', 'l'], rfl, rfl, by decide, by decide⟩
  | jbool b =>
    cases b
    . exact ⟨'f', ['a', 'l', 's', 'e'], rfl, rfl, by decide, by decide⟩
    . exact ⟨'t', ['r', 'u', 'e'], rfl, rfl, by decide, by decide⟩
  | jnat n =>
    have ⟨hDig, hLen, _⟩ := natToDigitsCore_props n
    cases hList : natToDigitsCore n with
    | nil => simp [hList] at hLen
    | cons c cs =>
      rw [hList] at hDig
      simp only [allDigits, List.all_cons, Bool.and_eq_true] at hDig
      cases hd : digitVal c with
      | none => simp [hd] at hDig
      | some d =>
        have hNotWs : isWs c = false := by
          unfold digitVal at hd; split at hd <;> first | contradiction | rfl
        have hNeBr : c ≠ ']' := by intro heq; subst heq; cases hd
        have hNeCb : c ≠ '}' := by intro heq; subst heq; cases hd
        exact ⟨c, cs, by simp [printJsonChars, hList], hNotWs, hNeBr, hNeCb⟩
  | jstr s => exact ⟨'"', escapeChars s.toList ++ ['"'], rfl, rfl, by decide, by decide⟩
  | jarr xs => exact ⟨'[', printListChars xs ++ [']'], rfl, rfl, by decide, by decide⟩
  | jobj kvs => exact ⟨'{', printObjChars kvs ++ ['}'], rfl, rfl, by decide, by decide⟩

theorem printJsonChars_len_pos (v : JsonVal) : (printJsonChars v).length >= 1 := by
  rcases printJsonChars_head_props v with ⟨c, cs, hEq, _, _, _⟩
  rw [hEq]; simp

theorem printListChars_len_ge (xs : List JsonVal) :
    xs.length <= (printListChars xs).length := by
  induction xs with
  | nil => simp [printListChars]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [printListChars, List.length_singleton]
      exact printJsonChars_len_pos x
    | cons y ys =>
      simp only [printListChars, List.length_append, List.length_cons] at ih ⊢
      have hx := printJsonChars_len_pos x
      omega

theorem printListChars_elem_lt (xs : List JsonVal) (x : JsonVal) (hx : x ∈ xs) :
    (printJsonChars x).length <= (printListChars xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; simp [printListChars]
    | cons z zs =>
      simp only [printListChars, List.length_append, List.length_cons]
      rw [List.mem_cons] at hx
      rcases hx with rfl | hMem
      . omega
      . have hSub := ih hMem; omega

theorem printObjChars_len_ge (kvs : List (String × JsonVal)) :
    kvs.length <= (printObjChars kvs).length := by
  induction kvs with
  | nil => simp [printObjChars]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    cases rest with
    | nil =>
      simp only [printObjChars, escapeJsonStringChars, List.length_append, List.length_cons]
      omega
    | cons q qs =>
      simp only [printObjChars, escapeJsonStringChars, List.length_append, List.length_cons] at ih ⊢
      omega

theorem printObjChars_val_lt (kvs : List (String × JsonVal)) (k : String) (v : JsonVal)
    (hMem : (k, v) ∈ kvs) :
    (printJsonChars v).length + 1 <= (printObjChars kvs).length := by
  induction kvs with
  | nil => cases hMem
  | cons p rest ih =>
    rcases p with ⟨k1, v1⟩
    cases rest with
    | nil =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      simp only [printObjChars, escapeJsonStringChars, List.length_append, List.length_cons]
      omega
    | cons q qs =>
      simp only [printObjChars, escapeJsonStringChars, List.length_append, List.length_cons]
      rw [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      . cases hEq; omega
      . have hSub := ih hTail; omega

end CampCite.Export.Proofs
