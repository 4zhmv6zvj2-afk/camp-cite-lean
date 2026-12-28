import CampCite.Export.Json

namespace CampCite.Export.Proofs

open CampCite.Export

theorem skipWs_quote (cs : List Char) : skipWs ('"' :: cs) = '"' :: cs := rfl
theorem skipWs_lbrack (cs : List Char) : skipWs ('[' :: cs) = '[' :: cs := rfl
theorem skipWs_rbrack (cs : List Char) : skipWs (']' :: cs) = ']' :: cs := rfl
theorem skipWs_lbrace (cs : List Char) : skipWs ('{' :: cs) = '{' :: cs := rfl
theorem skipWs_rbrace (cs : List Char) : skipWs ('}' :: cs) = '}' :: cs := rfl
theorem skipWs_comma (cs : List Char) : skipWs (',' :: cs) = ',' :: cs := rfl
theorem skipWs_colon (cs : List Char) : skipWs (':' :: cs) = ':' :: cs := rfl

private theorem hexVal_hexDigit (k : Nat) (hk : k < 16) :
    hexVal (hexDigit k) = some k := by
  have hMod : k % 16 = k := Nat.mod_eq_of_lt hk
  unfold hexDigit
  rw [hMod]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k' + 16 => omega

private theorem digitVal_decDigit (d : Nat) (hd : d < 10) :
    digitVal (decDigit d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d' + 10 => omega

private theorem char_ofNat_toNat (c : Char) : Char.ofNat c.toNat = c :=
  Char.ofNat_toNat c

private theorem escapeCharChars_len_pos (c : Char) : (escapeCharChars c).length >= 1 := by
  unfold escapeCharChars
  split
  . decide
  . decide
  . decide
  . decide
  . decide
  . dsimp only; split <;> simp

private theorem parseStringChars_plain_step (maxLen fuel : Nat) (c : Char)
    (tail acc : List Char) (len : Nat)
    (hq : c ≠ '"') (hbs : c ≠ '\\') (hCtrl : ¬(c.toNat < 0x20)) (hLen : ¬(len >= maxLen)) :
    parseStringChars maxLen (fuel + 1) (c :: tail) acc len =
      parseStringChars maxLen fuel tail (c :: acc) (len + 1) := by
  have _ := hq
  simp [parseStringChars, hbs, hCtrl, hLen]

theorem parseStringChars_escapeChars (maxLen : Nat) :
    ∀ (cs : List Char) (fuel : Nat) (rest acc : List Char) (len : Nat),
      fuel >= (escapeChars cs).length + 1 →
      len + cs.length <= maxLen →
      parseStringChars maxLen fuel (escapeChars cs ++ '"' :: rest) acc len =
        .ok (String.ofList (acc.reverse ++ cs), rest)
  | [], fuel, rest, acc, len, hFuel, _ => by
    cases fuel with
    | zero => simp [escapeChars] at hFuel
    | succ fuel' => simp [escapeChars, parseStringChars]
  | c :: cs, fuel, rest, acc, len, hFuel, hLen => by
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' =>
      have hNotGe : ¬(len >= maxLen) := by simp only [List.length_cons] at hLen; omega
      have hLen' : (len + 1) + cs.length <= maxLen := by simp only [List.length_cons] at hLen; omega
      have hFuelSub : fuel' >= (escapeChars cs).length + 1 := by
        simp only [escapeChars, List.length_append] at hFuel
        have hPos := escapeCharChars_len_pos c
        omega
      have hGoalRev : (c :: acc).reverse ++ cs = acc.reverse ++ (c :: cs) := by
        simp [List.reverse_cons, List.append_assoc]
      simp only [escapeChars, List.append_assoc]
      by_cases hq : c = '"'
      . subst hq
        simp only [escapeCharChars, List.cons_append, List.nil_append, parseStringChars, hNotGe, ↓reduceIte]
        rw [parseStringChars_escapeChars maxLen cs fuel' rest ('"' :: acc) (len + 1) hFuelSub hLen', hGoalRev]
      . by_cases hbs : c = '\\'
        . subst hbs
          simp only [escapeCharChars, List.cons_append, List.nil_append, parseStringChars, hNotGe, ↓reduceIte]
          rw [parseStringChars_escapeChars maxLen cs fuel' rest ('\\' :: acc) (len + 1) hFuelSub hLen', hGoalRev]
        . by_cases hnl : c = '\n'
          . subst hnl
            simp only [escapeCharChars, List.cons_append, List.nil_append, parseStringChars, hNotGe, ↓reduceIte]
            rw [parseStringChars_escapeChars maxLen cs fuel' rest ('\n' :: acc) (len + 1) hFuelSub hLen', hGoalRev]
          . by_cases hcr : c = '\r'
            . subst hcr
              simp only [escapeCharChars, List.cons_append, List.nil_append, parseStringChars, hNotGe, ↓reduceIte]
              rw [parseStringChars_escapeChars maxLen cs fuel' rest ('\r' :: acc) (len + 1) hFuelSub hLen', hGoalRev]
            . by_cases htb : c = '\t'
              . subst htb
                simp only [escapeCharChars, List.cons_append, List.nil_append, parseStringChars, hNotGe, ↓reduceIte]
                rw [parseStringChars_escapeChars maxLen cs fuel' rest ('\t' :: acc) (len + 1) hFuelSub hLen', hGoalRev]
              . have hEsc : escapeCharChars c =
                    if c.toNat < 0x20 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
                    else [c] := by
                  unfold escapeCharChars
                  split <;> first | contradiction | rfl
                rw [hEsc]
                by_cases hCtrl : c.toNat < 0x20
                . simp only [hCtrl, ↓reduceIte, List.cons_append, List.nil_append, parseStringChars, hNotGe]
                  have hHZero : hexVal '0' = some 0 := rfl
                  have hH1 : hexVal (hexDigit (c.toNat / 16)) = some (c.toNat / 16) :=
                    hexVal_hexDigit _ (by omega)
                  have hH0 : hexVal (hexDigit (c.toNat % 16)) = some (c.toNat % 16) :=
                    hexVal_hexDigit _ (by omega)
                  rw [hHZero, hH1, hH0]
                  dsimp only
                  have hCp : 0 * 4096 + 0 * 256 + c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
                  rw [hCp]
                  have hNotSurr : ¬(0xD800 ≤ c.toNat ∧ c.toNat ≤ 0xDFFF) := by omega
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hNotSurr, ↓reduceIte, char_ofNat_toNat]
                  rw [parseStringChars_escapeChars maxLen cs fuel' rest (c :: acc) (len + 1) hFuelSub hLen', hGoalRev]
                . simp only [hCtrl, ↓reduceIte, List.cons_append, List.nil_append]
                  rw [parseStringChars_plain_step maxLen fuel' c _ acc len hq hbs hCtrl hNotGe]
                  rw [parseStringChars_escapeChars maxLen cs fuel' rest (c :: acc) (len + 1) hFuelSub hLen', hGoalRev]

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
    (hDig : allDigits ds = true) :
    parseNatDigits (ds ++ rest) acc count =
      parseNatDigits rest (foldNatDigits acc ds) (count + ds.length) := by
  induction ds generalizing acc count with
  | nil => simp [foldNatDigits]
  | cons c cs ih =>
    simp only [allDigits, List.all_cons, Bool.and_eq_true] at hDig
    cases hd : digitVal c with
    | none => simp [hd] at hDig
    | some d =>
      simp only [List.cons_append, parseNatDigits, foldNatDigits, hd, List.length_cons]
      rw [ih (acc * 10 + d) (count + 1) hDig.2]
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
    (hRest : noLeadingDigit rest) :
    parseNatDigits (natToDigitsCore n ++ rest) 0 0 = .ok (n, rest) := by
  have ⟨hDig, hLen, hFold⟩ := natToDigitsCore_props n
  rw [parseNatDigits_allDigits_append _ _ 0 0 hDig, hFold]
  have hNeNil : natToDigitsCore n ≠ [] := by
    intro h; rw [h] at hLen; simp at hLen
  cases rest with
  | nil => simp [parseNatDigits, hNeNil]
  | cons c cs =>
    simp only [noLeadingDigit] at hRest
    simp [parseNatDigits, hRest, hNeNil]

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
