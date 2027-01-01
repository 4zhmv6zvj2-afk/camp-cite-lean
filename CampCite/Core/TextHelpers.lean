import CampCite.Core.CleanText
import CampCite.Core.Title

namespace CampCite.Core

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

def isAsciiUpper (c : Char) : Bool := 'A' <= c && c <= 'Z'
def isAsciiLower (c : Char) : Bool := 'a' <= c && c <= 'z'
def isAsciiAlpha (c : Char) : Bool := isAsciiUpper c || isAsciiLower c
def isAsciiDigit (c : Char) : Bool := '0' <= c && c <= '9'
def isAsciiAlnum (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c

def hasUpperAscii (cs : List Char) : Bool :=
  cs.any isAsciiUpper

def isAllUpperWord (cs : List Char) : Bool :=
  let letters := cs.filter isAsciiAlpha
  !letters.isEmpty && letters.all isAsciiUpper

def hasInternalUpper : List Char → Bool
  | [] | [_] => false
  | _ :: rest => rest.any isAsciiUpper

def isAcronymOrMixed (cs : List Char) : Bool :=
  let uppers := cs.filter isAsciiUpper
  match cs with
  | [] => false
  | c :: rest => uppers.length >= 2 || (rest.any isAsciiUpper && !isAsciiUpper c)

def mapFirstCharClean (f : Char → Char)
    (hf : ∀ c, isForbiddenControl c = false → isForbiddenControl (f c) = false)
    (t : CleanText) : CleanText :=
  match h : t.chars with
  | [] => t
  | c :: cs =>
    let u := f c
    if u == c then t
    else
      ⟨u :: cs, by
        have hClean := t.clean
        rw [h] at hClean
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
        have hu : isForbiddenControl u = false := hf c hClean.1
        simp only [isCleanChars, List.all_cons, hu, hClean.2, Bool.not_false, Bool.and_self]⟩

def capitalizeFirstAsciiClean (t : CleanText) : CleanText :=
  mapFirstCharClean Title.asciiToUpper Title.asciiToUpper_preserves_clean t

def isClosingDoubleQuote (c : Char) : Bool :=
  c == '"' || c == '”'

def endsWithClosingDoubleQuote (t : CleanText) : Bool :=
  match t.chars.getLast? with
  | some c => isClosingDoubleQuote c
  | none => false

def isTrailingNoiseChar (c : Char) : Bool :=
  c == ',' || c == ':' || c == ';' || isUnicodeWhitespace c

def stripTrailingWhere (pred : Char → Bool) (t : CleanText) : CleanText :=
  let rev := t.chars.reverse.dropWhile pred
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile pred _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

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

def containsSublist : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle => listHasPrefix (h :: t) needle || containsSublist t needle

def parseAsciiNat? (cs : List Char) (maxDigits : Option Nat := none) : Option Nat :=
  match cs with
  | [] => none
  | _ =>
    let tooLong : Bool := match maxDigits with
      | some m => decide (cs.length > m)
      | none => false
    if tooLong then none
    else
      cs.foldlM (fun acc c =>
        if isAsciiDigit c then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

def ordinalSuffix (n : Nat) : CleanText :=
  let rem100 := n % 100
  if rem100 == 11 || rem100 == 12 || rem100 == 13 then CleanText.mkClean "th"
  else match n % 10 with
    | 1 => CleanText.mkClean "st"
    | 2 => CleanText.mkClean "nd"
    | 3 => CleanText.mkClean "rd"
    | _ => CleanText.mkClean "th"

end CampCite.Core
