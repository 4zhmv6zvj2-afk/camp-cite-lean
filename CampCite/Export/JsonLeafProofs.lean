import CampCite.Export.Json
import CampCite.Export.JsonNatProofs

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

private theorem char_ofNat_toNat (c : Char) : Char.ofNat c.toNat = c :=
  Char.ofNat_toNat c

private theorem char_toNat_bounds (c : Char) :
    c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000) := by
  have hv := c.valid
  unfold UInt32.isValidChar at hv
  simp only [Char.toNat]
  rcases hv with h1 | ⟨h2, h3⟩
  . left; exact h1
  . right; exact ⟨by omega, h3⟩

private theorem hexVal_unicode4 (n : Nat) (hn : n <= 0xFFFF) :
    hexVal (hexDigit (n / 4096)) = some (n / 4096) ∧
    hexVal (hexDigit ((n / 256) % 16)) = some ((n / 256) % 16) ∧
    hexVal (hexDigit ((n / 16) % 16)) = some ((n / 16) % 16) ∧
    hexVal (hexDigit (n % 16)) = some (n % 16) ∧
    (n / 4096) * 4096 + ((n / 256) % 16) * 256 + ((n / 16) % 16) * 16 + (n % 16) = n :=
  ⟨hexVal_hexDigit _ (by omega), hexVal_hexDigit _ (by omega),
   hexVal_hexDigit _ (by omega), hexVal_hexDigit _ (by omega), by omega⟩

private theorem parseStringChars_plain_step (maxLen fuel : Nat) (c : Char)
    (tail acc : List Char) (len : Nat)
    (hq : c ≠ '"') (hbs : c ≠ '\\') (hCtrl : ¬(c.toNat < 0x20)) (hLen : ¬(len >= maxLen)) :
    parseStringChars maxLen (fuel + 1) (c :: tail) acc len =
      parseStringChars maxLen fuel tail (c :: acc) (len + 1) := by
  conv => lhs; unfold parseStringChars
  split
  . contradiction
  . rename_i _ heq; cases heq; exact absurd rfl hq
  . rename_i _ _ heq; cases heq; exact absurd rfl hbs
  . rename_i heq; cases heq; exact absurd rfl hbs
  . rename_i c' rest' _ _ _ heq
    cases heq
    simp only [hCtrl, hLen, ↓reduceIte]

private theorem parseUnicodeEscape_bmp (c : Char) (tail : List Char) (hBmp : c.toNat <= 0xFFFF) :
    parseUnicodeEscape (hexDigit (c.toNat / 4096) :: hexDigit ((c.toNat / 256) % 16) ::
      hexDigit ((c.toNat / 16) % 16) :: hexDigit (c.toNat % 16) :: tail) = .ok (c, tail) := by
  unfold parseUnicodeEscape
  dsimp only
  have ⟨h1, h2, h3, h4, hSum⟩ := hexVal_unicode4 c.toNat hBmp
  rw [h1, h2, h3, h4]
  dsimp only
  rw [hSum]
  have hBounds := char_toNat_bounds c
  have hNotHi : ¬(0xD800 ≤ c.toNat ∧ c.toNat ≤ 0xDBFF) := by omega
  have hNotLo : ¬(0xDC00 ≤ c.toNat ∧ c.toNat ≤ 0xDFFF) := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, hNotHi, hNotLo, ↓reduceIte, char_ofNat_toNat]

private theorem parseUnicodeEscape_surrogate (hi lo : Nat) (tail : List Char)
    (hHi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF) (hLo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) :
    parseUnicodeEscape (hexDigit (hi / 4096) :: hexDigit ((hi / 256) % 16) ::
      hexDigit ((hi / 16) % 16) :: hexDigit (hi % 16) ::
      '\\' :: 'u' :: hexDigit (lo / 4096) :: hexDigit ((lo / 256) % 16) ::
      hexDigit ((lo / 16) % 16) :: hexDigit (lo % 16) :: tail) =
      .ok (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)), tail) := by
  unfold parseUnicodeEscape
  dsimp only
  have ⟨h1, h2, h3, h4, hSumHi⟩ := hexVal_unicode4 hi (by omega)
  have ⟨l1, l2, l3, l4, hSumLo⟩ := hexVal_unicode4 lo (by omega)
  rw [h1, h2, h3, h4]
  dsimp only
  rw [hSumHi]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hHi, and_self, ↓reduceIte]
  rw [l1, l2, l3, l4]
  dsimp only
  rw [hSumLo]
  simp only [hLo, and_self, ↓reduceIte]

private theorem surrogate_math (n : Nat) (hGe : 0x10000 ≤ n) (hLt : n < 0x110000) :
    let u := n - 0x10000
    let hi := 0xD800 + u / 0x400
    let lo := 0xDC00 + u % 0x400
    (0xD800 ≤ hi ∧ hi ≤ 0xDBFF) ∧
    (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) ∧
    0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) = n := by
  dsimp only
  have hDiv : (n - 0x10000) / 0x400 < 0x400 := Nat.div_lt_of_lt_mul (by omega)
  have hMod : (n - 0x10000) % 0x400 < 0x400 := Nat.mod_lt _ (by decide)
  have hDM := Nat.div_add_mod (n - 0x10000) 0x400
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_comm _ 0x400]
  omega

private theorem escapeCharChars_other (c : Char)
    (hq : c ≠ '"') (hbs : c ≠ '\\') (hnl : c ≠ '\n') (hcr : c ≠ '\r') (htb : c ≠ '\t') :
    escapeCharChars c =
      if c.toNat < 0x20 || CampCite.Core.isForbiddenControl c then
        if c.toNat <= 0xFFFF then unicodeEscape4 c.toNat
        else
          let u := c.toNat - 0x10000
          unicodeEscape4 (0xD800 + u / 0x400) ++ unicodeEscape4 (0xDC00 + u % 0x400)
      else [c] := by
  unfold escapeCharChars
  split <;> first | contradiction | rfl

private theorem parseStringChars_u_step (maxLen fuel : Nat) (rest acc : List Char) (len : Nat)
    (hNotGe : ¬(len >= maxLen)) :
    parseStringChars maxLen (fuel + 1) ('\\' :: 'u' :: rest) acc len =
      match parseUnicodeEscape rest with
      | .ok (ch, after) => parseStringChars maxLen fuel after (ch :: acc) (len + 1)
      | .error e => .error e := by
  conv => lhs; unfold parseStringChars
  simp only [hNotGe, ↓reduceIte]
  rfl

private theorem parseStringChars_escapeChar_step (maxLen fuel : Nat) (c : Char)
    (tail acc : List Char) (len : Nat) (hNotGe : ¬(len >= maxLen))
    (hq : c ≠ '"') (hbs : c ≠ '\\') (hnl : c ≠ '\n') (hcr : c ≠ '\r') (htb : c ≠ '\t') :
    parseStringChars maxLen (fuel + 1) (escapeCharChars c ++ tail) acc len =
      parseStringChars maxLen fuel tail (c :: acc) (len + 1) := by
  rw [escapeCharChars_other c hq hbs hnl hcr htb]
  by_cases hCond : (c.toNat < 0x20 || CampCite.Core.isForbiddenControl c) = true
  . simp only [hCond, ↓reduceIte]
    by_cases hBmp : c.toNat <= 0xFFFF
    . simp only [hBmp, ↓reduceIte, unicodeEscape4, List.cons_append, List.nil_append]
      rw [parseStringChars_u_step maxLen fuel _ acc len hNotGe, parseUnicodeEscape_bmp c tail hBmp]
    . simp only [hBmp, ↓reduceIte, unicodeEscape4, List.cons_append, List.nil_append]
      have hBounds := char_toNat_bounds c
      have ⟨hHi, hLo, hComb⟩ := surrogate_math c.toNat (by omega) (by omega)
      rw [parseStringChars_u_step maxLen fuel _ acc len hNotGe,
        parseUnicodeEscape_surrogate _ _ tail hHi hLo, hComb, char_ofNat_toNat]
  . have hCtrl : ¬(c.toNat < 0x20) := by
      intro hlt
      apply hCond
      simp [hlt]
    have hCondF : (c.toNat < 0x20 || CampCite.Core.isForbiddenControl c) = false :=
      Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    exact parseStringChars_plain_step maxLen fuel c tail acc len hq hbs hCtrl hNotGe

private theorem revPrepend_eq (xs acc : List Char) :
    revPrepend xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp [revPrepend, ih, List.reverse_cons, List.append_assoc]

private theorem escapeCharsAux_eq (acc cs : List Char) :
    escapeCharsAux acc cs = acc.reverse ++ escapeCharsAux [] cs := by
  induction cs generalizing acc with
  | nil => simp [escapeCharsAux]
  | cons c rest ih =>
    unfold escapeCharsAux
    rw [ih (revPrepend (escapeCharChars c) acc), ih (revPrepend (escapeCharChars c) [])]
    rw [revPrepend_eq, revPrepend_eq, List.append_nil, List.reverse_append, List.reverse_reverse, List.append_assoc]

private theorem escapeChars_cons (c : Char) (cs : List Char) :
    escapeChars (c :: cs) = escapeCharChars c ++ escapeChars cs := by
  conv => lhs; unfold escapeChars escapeCharsAux
  rw [escapeCharsAux_eq, revPrepend_eq, List.append_nil, List.reverse_reverse]
  rfl

theorem parseStringChars_escapeChars (maxLen : Nat) :
    ∀ (cs : List Char) (fuel : Nat) (rest acc : List Char) (len : Nat),
      fuel >= cs.length + 1 →
      len + cs.length <= maxLen →
      parseStringChars maxLen fuel (escapeChars cs ++ '"' :: rest) acc len =
        .ok (String.ofList (acc.reverse ++ cs), rest)
  | [], fuel, rest, acc, len, hFuel, _ => by
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' => simp [escapeChars, escapeCharsAux, parseStringChars]
  | c :: cs, fuel, rest, acc, len, hFuel, hLen => by
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' =>
      have hNotGe : ¬(len >= maxLen) := by simp only [List.length_cons] at hLen; omega
      have hLen' : (len + 1) + cs.length <= maxLen := by simp only [List.length_cons] at hLen; omega
      have hFuelSub : fuel' >= cs.length + 1 := by simp only [List.length_cons] at hFuel; omega
      have hGoalRev : (c :: acc).reverse ++ cs = acc.reverse ++ (c :: cs) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [escapeChars_cons, List.append_assoc]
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
              . rw [parseStringChars_escapeChar_step maxLen fuel' c _ acc len hNotGe hq hbs hnl hcr htb]
                rw [parseStringChars_escapeChars maxLen cs fuel' rest (c :: acc) (len + 1) hFuelSub hLen', hGoalRev]

end CampCite.Export.Proofs
