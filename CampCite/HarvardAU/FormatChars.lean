import CampCite.Core
import CampCite.HarvardAU.Section

namespace CampCite.HarvardAU.FormatText

open CampCite.Core

theorem isCleanChars_reverse_eq (cs : List Char) :
    isCleanChars cs.reverse = isCleanChars cs := by
  simp [isCleanChars, List.all_reverse]

theorem isCleanChars_drop (n : Nat) (cs : List Char)
    (h : isCleanChars cs = true) : isCleanChars (cs.drop n) = true := by
  induction n generalizing cs with
  | zero => exact h
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons _ rest =>
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
      exact ih rest h.2

private theorem isCleanChars_flatMap_chars (xs : List CleanText) :
    isCleanChars (xs.flatMap CleanText.chars) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, isCleanChars_append, x.clean, ih, Bool.and_self]

def concatCleanLinear (xs : List CleanText) : CleanText :=
  ⟨xs.flatMap CleanText.chars, isCleanChars_flatMap_chars xs⟩

private def intersperseClean (sep : CleanText) : List CleanText → List CleanText
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: intersperseClean sep xs

def intercalateCleanLinear (sep : CleanText) (xs : List CleanText) : CleanText :=
  concatCleanLinear (intersperseClean sep xs)

def stripTrailingDotClean (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | '.' :: rest =>
    ⟨rest.reverse, by
      have h1 : isCleanChars t.chars.reverse = true := by
        rw [isCleanChars_reverse_eq]; exact t.clean
      rw [hRev] at h1
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h1
      rw [isCleanChars_reverse_eq]; exact h1.2⟩
  | _ => t

def stripTrailingCommasAndDotsClean (t : CleanText) : CleanText :=
  let pred := fun c => c == ',' || c == '.' || isUnicodeWhitespace c
  let rev := t.chars.reverse.dropWhile pred
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile pred _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

def stripTrailingCommasClean (t : CleanText) : CleanText :=
  let pred := fun c => c == ',' || isUnicodeWhitespace c
  let rev := t.chars.reverse.dropWhile pred
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile pred _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

def stripSingleTrailingDotChars (cs : List Char) : List Char :=
  match cs.reverse with
  | '.' :: '.' :: _ => cs
  | '.' :: r => r.reverse
  | _ => cs

def stripStrayTrailingPeriod (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  match t1.chars.reverse with
  | '.' :: '.' :: _ => t1
  | '.' :: _ => stripTrailingDotClean t1
  | _ => t1

def isAsciiUpper (c : Char) : Bool := 'A' <= c && c <= 'Z'
def isAsciiLower (c : Char) : Bool := 'a' <= c && c <= 'z'
def isAsciiAlpha (c : Char) : Bool := isAsciiUpper c || isAsciiLower c
def isAsciiDigit (c : Char) : Bool := '0' <= c && c <= '9'

def isLetterChar (c : Char) : Bool :=
  isAsciiAlpha c || c.toNat >= 0xC0

def isDashChar (c : Char) : Bool :=
  c == '-' || c == '‐' || c == '‑' || c == '‒' || c == '–' || c == '—'

def toAsciiHyphenChar (c : Char) : Char :=
  if isDashChar c then '-' else c

private theorem toAsciiHyphenChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (toAsciiHyphenChar c) = false := by
  unfold toAsciiHyphenChar
  split
  . rfl
  . exact h

private theorem map_toAsciiHyphen_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map toAsciiHyphenChar) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨toAsciiHyphenChar_clean c h.1, ih h.2⟩

def normalizeToAsciiHyphens (t : CleanText) : CleanText :=
  ⟨t.chars.map toAsciiHyphenChar, map_toAsciiHyphen_clean t.chars t.clean⟩

def splitOnCharClean (sep : Char) (dropEmpty : Bool) (t : CleanText) : List CleanText :=
  let rec go (cur : List Char) (hCur : isCleanChars cur = true) (acc : List CleanText) :
      (cs : List Char) → isCleanChars cs = true → List CleanText
    | [], _ =>
      let acc' :=
        if dropEmpty && cur.isEmpty then acc
        else ⟨cur.reverse, by rw [isCleanChars_reverse_eq]; exact hCur⟩ :: acc
      acc'.reverse
    | c :: rest, hAll =>
      have hSplit : (!isForbiddenControl c) = true ∧ isCleanChars rest = true := by
        simpa only [isCleanChars, List.all_cons, Bool.and_eq_true] using hAll
      if c == sep then
        let acc' :=
          if dropEmpty && cur.isEmpty then acc
          else ⟨cur.reverse, by rw [isCleanChars_reverse_eq]; exact hCur⟩ :: acc
        go [] rfl acc' rest hSplit.2
      else
        go (c :: cur) (by simp only [isCleanChars, List.all_cons, hSplit.1, Bool.true_and]; exact hCur)
          acc rest hSplit.2
  go [] rfl [] t.chars t.clean

def splitWordsClean (t : CleanText) : List CleanText :=
  splitOnCharClean ' ' true (Title.trimCollapseClean t)

/-- Uppercase ASCII, Latin-1, and Latin Extended-A lowercase code points. -/
def unicodeToUpper (c : Char) : Char :=
  let n := c.toNat
  if 0x61 <= n && n <= 0x7A then Char.ofNat (n - 32)
  else if (0xE0 <= n && n <= 0xF6) || (0xF8 <= n && n <= 0xFE) then Char.ofNat (n - 32)
  else if n == 0xFF then Char.ofNat 0x178
  else if (0x101 <= n && n <= 0x12F && n % 2 == 1) ||
          (0x133 <= n && n <= 0x137 && n % 2 == 1) ||
          (0x13A <= n && n <= 0x148 && n % 2 == 0) ||
          (0x14B <= n && n <= 0x177 && n % 2 == 1) ||
          (0x17A <= n && n <= 0x17E && n % 2 == 0) then
    Char.ofNat (n - 1)
  else c

private theorem isForbiddenControl_of_upper_bounds (m : Nat)
    (hm : (0x41 <= m ∧ m <= 0x5A) ∨ (0xC0 <= m ∧ m <= 0xFE) ∨ (0x100 <= m ∧ m <= 0x17E)) :
    isForbiddenControl (Char.ofNat m) = false := by
  have hv : (Char.ofNat m).toNat = m := by
    have hvalid : Nat.isValidChar m := by
      unfold Nat.isValidChar
      omega
    simp [Char.ofNat, Char.ofNatAux, hvalid, Char.toNat]
  unfold isForbiddenControl
  rw [hv]
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

theorem unicodeToUpper_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (unicodeToUpper c) = false := by
  unfold unicodeToUpper
  dsimp only
  split
  . next h1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact isForbiddenControl_of_upper_bounds (c.toNat - 32) (by omega)
  . split
    . next h2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact isForbiddenControl_of_upper_bounds (c.toNat - 32) (by omega)
    . split
      . exact isForbiddenControl_of_upper_bounds 0x178 (by omega)
      . split
        . next h4 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
          exact isForbiddenControl_of_upper_bounds (c.toNat - 1) (by omega)
        . exact h

def stripHandleSigilChars : List Char → List Char
  | '@' :: rest => rest
  | 'u' :: '/' :: rest | 'U' :: '/' :: rest => rest
  | 'r' :: '/' :: rest | 'R' :: '/' :: rest => rest
  | cs => cs

end CampCite.HarvardAU.FormatText
