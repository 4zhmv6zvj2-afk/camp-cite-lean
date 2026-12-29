namespace CampCite.Core

def isForbiddenControl (c : Char) : Bool :=
  let n := c.toNat
  n <= 0x1F || (0x7F <= n && n <= 0x9F) ||
  n == 0x00AD || n == 0x034F || n == 0x061C || n == 0x180E ||
  n == 0x200B || n == 0x200E || n == 0x200F ||
  (0x2028 <= n && n <= 0x202E) || (0x2060 <= n && n <= 0x206F) ||
  n == 0xFEFF || (0xFFF9 <= n && n <= 0xFFFB) ||
  (0xE0000 <= n && n <= 0xE0FFF)

def isUnicodeWhitespace (c : Char) : Bool :=
  if c == ' ' then true
  else
    let n := c.toNat
    if 0x21 <= n && n <= 0x7E then false
    else
      n == 0x09 || n == 0x0A || n == 0x0D || n == 0x0B || n == 0x0C ||
      n == 0x00A0 || n == 0x1680 || (0x2000 <= n && n <= 0x200A) ||
      n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
      n == 0x2800 || n == 0x3000 || n == 0x3164

def isBlankChar (c : Char) : Bool :=
  let n := c.toNat
  isUnicodeWhitespace c ||
  n == 0x115F || n == 0x1160 || n == 0x17B4 || n == 0x17B5 ||
  n == 0x200C || n == 0x200D || n == 0xFFA0 || n == 0xFFFC

def isIllegalUrlChar (c : Char) : Bool :=
  isForbiddenControl c || isBlankChar c ||
  c == '<' || c == '>' || c == '"' || c == '\\' ||
  c == '{' || c == '}' || c == '|' || c == '^' || c == '`'

def isCleanChars (cs : List Char) : Bool :=
  cs.all (fun c => !isForbiddenControl c)

def isCleanString (s : String) : Bool :=
  isCleanChars s.toList

def listHasPrefix : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && listHasPrefix xs ys

def startsWithPrefix (s pre : String) : Bool :=
  listHasPrefix s.toList pre.toList

def endsWithDotChars (cs : List Char) : Bool :=
  cs.getLast? == some '.'

def endsWithDot (s : String) : Bool :=
  endsWithDotChars s.toList

def stripHttpSchemeChars : List Char → Option (List Char)
  | 'h' :: 't' :: 't' :: 'p' :: 's' :: ':' :: '/' :: '/' :: rest => some rest
  | 'h' :: 't' :: 't' :: 'p' :: ':' :: '/' :: '/' :: rest => some rest
  | _ => none

private def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def isAsciiHex (c : Char) : Bool :=
  isAsciiDigit c || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def isDnsLabelChar (c : Char) : Bool :=
  isAsciiDigit c || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '-'

private def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | c :: rest =>
      if c == sep then go [] (cur.reverse :: acc) rest
      else go (c :: cur) acc rest
  go [] [] cs

def hasDoubleDot : List Char → Bool
  | '.' :: '.' :: _ => true
  | _ :: cs => hasDoubleDot cs
  | [] => false

private def validPortChars : List Char → Bool
  | [] => false
  | '0' :: _ => false
  | port =>
    if port.length <= 5 && port.all isAsciiDigit then
      let n := port.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      1 <= n && n <= 65535
    else false

private def validIpv4Octet : List Char → Bool
  | ['0'] => true
  | '0' :: _ => false
  | o =>
    !o.isEmpty && o.length <= 3 && o.all isAsciiDigit &&
    o.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 <= 255

private def validIpv4Chars (cs : List Char) : Bool :=
  let octets := splitOnChar '.' cs
  octets.length == 4 && octets.all validIpv4Octet

private def validH16 (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length <= 4 && cs.all isAsciiHex

private def ipv6GroupCount (allowIpv4 : Bool) : List (List Char) → Option Nat
  | [] => some 0
  | [g] =>
    if validH16 g then some 1
    else if allowIpv4 && validIpv4Chars g then some 2
    else none
  | g :: rest =>
    if validH16 g then (ipv6GroupCount allowIpv4 rest).map (fun n => n + 1)
    else none

private def findDoubleColon (revLeft : List Char) : List Char → Option (List Char × List Char)
  | ':' :: ':' :: right => some (revLeft.reverse, right)
  | c :: rest => findDoubleColon (c :: revLeft) rest
  | [] => none

private def validIpv6Chars (cs : List Char) : Bool :=
  if cs.isEmpty then false
  else
    match findDoubleColon [] cs with
    | some (left, right) =>
      let lParts := if left.isEmpty then [] else splitOnChar ':' left
      let rParts := if right.isEmpty then [] else splitOnChar ':' right
      match ipv6GroupCount false lParts, ipv6GroupCount true rParts with
      | some l, some r => l + r < 8
      | _, _ => false
    | none =>
      match ipv6GroupCount true (splitOnChar ':' cs) with
      | some n => n == 8
      | none => false

private def validDnsLabel : List Char → Bool
  | [] => false
  | lbl@(h :: _) =>
    lbl.length <= 63 && h != '-' && lbl.getLast? != some '-' && lbl.all isDnsLabelChar

private def validHostChars (host : List Char) : Bool :=
  !host.isEmpty && host.length <= 253 && (splitOnChar '.' host).all validDnsLabel

private def validAuthorityChars (auth : List Char) : Bool :=
  if auth.isEmpty || auth.contains '@' then false
  else
    match auth with
    | '[' :: rest =>
      let inside := rest.takeWhile (fun c => c != ']')
      let after := rest.drop inside.length
      match after with
      | ']' :: tail =>
        validIpv6Chars inside &&
        match tail with
        | [] => true
        | ':' :: port => validPortChars port
        | _ => false
      | _ => false
    | _ =>
      let host := auth.takeWhile (fun c => c != ':')
      let after := auth.drop host.length
      validHostChars host &&
      match after with
      | [] => true
      | ':' :: port => validPortChars port
      | _ => false

def hasHttpSchemeChars (cs : List Char) : Bool :=
  match stripHttpSchemeChars cs with
  | none => false
  | some rest =>
    if !rest.all (fun c => !isIllegalUrlChar c) then false
    else
      let auth := rest.takeWhile (fun c => c != '/' && c != '?' && c != '#')
      validAuthorityChars auth

def hasHttpScheme (s : String) : Bool :=
  hasHttpSchemeChars s.toList

def isDoiUrlChars (cs : List Char) : Bool :=
  listHasPrefix cs "https://doi.org/".toList || listHasPrefix cs "http://doi.org/".toList ||
  listHasPrefix cs "https://dx.doi.org/".toList || listHasPrefix cs "http://dx.doi.org/".toList

def stripDoiPrefixChars (cs : List Char) : Option (List Char) :=
  if listHasPrefix cs "https://doi.org/".toList then some (cs.drop 16)
  else if listHasPrefix cs "http://doi.org/".toList then some (cs.drop 15)
  else if listHasPrefix cs "https://dx.doi.org/".toList then some (cs.drop 19)
  else if listHasPrefix cs "http://dx.doi.org/".toList then some (cs.drop 18)
  else none

private def validDoiReg (reg : List Char) : Bool :=
  let leadDigits := reg.takeWhile isAsciiDigit
  leadDigits.length >= 4 &&
  reg.all (fun c => isAsciiDigit c || c == '.') &&
  reg.getLast? != some '.' && !hasDoubleDot reg

def isValidDoiChars (cs : List Char) : Bool :=
  match stripDoiPrefixChars cs with
  | none => false
  | some ('1' :: '0' :: '.' :: after10) =>
    let reg := after10.takeWhile (fun c => c != '/')
    let afterReg := after10.drop reg.length
    match afterReg with
    | '/' :: s0 :: _ =>
      validDoiReg reg && s0 != '?' && s0 != '#' && s0 != '/'
    | _ => false
  | some _ => false

theorem isCleanChars_append (a b : List Char) :
    isCleanChars (a ++ b) = (isCleanChars a && isCleanChars b) := by
  simp [isCleanChars, List.all_append]

/-- Pure algebraic clean text backed by `List Char` so kernel reduction avoids `ByteArray` overhead. -/
structure CleanText where
  chars : List Char
  clean : isCleanChars chars = true
  deriving Repr

instance : DecidableEq CleanText := fun a b =>
  if h : a.chars = b.chars then
    isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else
    isFalse (fun hEq => h (congrArg CleanText.chars hEq))

namespace CleanText

def val (t : CleanText) : String :=
  String.ofList t.chars

def empty : CleanText := ⟨[], rfl⟩

def isEmpty (t : CleanText) : Bool :=
  t.chars.isEmpty

def isWhitespaceChar (c : Char) : Bool :=
  isUnicodeWhitespace c

def isBlank (t : CleanText) : Bool :=
  t.chars.all isBlankChar

def ofChars? (cs : List Char) : Option CleanText :=
  if h : isCleanChars cs = true then
    some ⟨cs, h⟩
  else
    none

def ofString? (s : String) : Option CleanText :=
  ofChars? s.toList

def mkClean (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  ⟨s.toList, h⟩

def append (a b : CleanText) : CleanText :=
  ⟨a.chars ++ b.chars, by rw [isCleanChars_append, a.clean, b.clean]; rfl⟩

def concat (xs : List CleanText) : CleanText :=
  xs.foldl append empty

def intercalate (sep : CleanText) : List CleanText → CleanText
  | [] => empty
  | [x] => x
  | x :: xs => append x (append sep (intercalate sep xs))

private def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private theorem digitChar_clean (d : Nat) :
    isForbiddenControl (digitChar d) = false := by
  unfold digitChar
  split <;> rfl

private def natToDigitsAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let d := digitChar (n % 10)
    let next := n / 10
    if next == 0 then d :: acc
    else natToDigitsAux fuel' next (d :: acc)

private theorem natToDigitsAux_clean (fuel n : Nat) (acc : List Char)
    (hAcc : isCleanChars acc = true) :
    isCleanChars (natToDigitsAux fuel n acc) = true := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ fuel' ih =>
    unfold natToDigitsAux
    have hd : (!isForbiddenControl (digitChar (n % 10))) = true := by
      rw [digitChar_clean]; rfl
    have hCons : isCleanChars (digitChar (n % 10) :: acc) = true := by
      simp only [isCleanChars, List.all_cons, hd, Bool.true_and]
      exact hAcc
    by_cases hZero : (n / 10 == 0) = true
    . simp only [hZero, ↓reduceIte]
      exact hCons
    . simp only [hZero]
      exact ih (n / 10) (digitChar (n % 10) :: acc) hCons

def ofNat (n : Nat) : CleanText :=
  ⟨natToDigitsAux 32 n [], natToDigitsAux_clean 32 n [] rfl⟩

end CleanText

inductive TextStyle where
  | plain
  | italic
  | bold
  | superscript
  | smallCaps
  deriving DecidableEq, Repr

structure TextRun where
  style : TextStyle
  text : CleanText
  deriving DecidableEq, Repr

abbrev StyledText := List TextRun

namespace StyledText

def plainRun (t : CleanText) : TextRun :=
  { style := .plain, text := t }

def italicRun (t : CleanText) : TextRun :=
  { style := .italic, text := t }

private def normalizeAux : List TextRun → List TextRun
  | [] => []
  | r :: rs =>
    let tail := normalizeAux rs
    if r.text.isEmpty then
      tail
    else
      match tail with
      | [] => [r]
      | next :: rest =>
        if r.style == next.style then
          { style := r.style, text := CleanText.append r.text next.text } :: rest
        else
          r :: next :: rest

def normalize (runs : List TextRun) : StyledText :=
  normalizeAux runs

def isNormalized : StyledText → Bool
  | [] => true
  | [r] => !r.text.isEmpty
  | r1 :: r2 :: rest =>
    !r1.text.isEmpty && (r1.style != r2.style) && isNormalized (r2 :: rest)

def plainChars (st : StyledText) : List Char :=
  st.flatMap (fun r => r.text.chars)

def plainText (st : StyledText) : String :=
  String.ofList st.plainChars

def allClean (st : StyledText) : Bool :=
  st.all (fun r => isCleanChars r.text.chars)

theorem allClean_of_runs (st : StyledText) : allClean st = true := by
  induction st with
  | nil => rfl
  | cons r rs ih =>
    simp only [allClean, List.all_cons, r.text.clean, Bool.true_and]
    exact ih

private theorem append_nonempty_left (a b : CleanText) (ha : a.isEmpty = false) :
    (CleanText.append a b).isEmpty = false := by
  simp only [CleanText.isEmpty, CleanText.append] at *
  cases h : a.chars with
  | nil => simp [h] at ha
  | cons _ _ => rfl

private theorem normalizeAux_isNormalized (runs : List TextRun) :
    isNormalized (normalizeAux runs) = true := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    unfold normalizeAux
    by_cases hEmp : r.text.isEmpty = true
    . simp [hEmp, ih]
    . have hNotEmp : r.text.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte]
      cases hTail : normalizeAux rs with
      | nil =>
        simp [isNormalized, hNotEmp]
      | cons next rest =>
        rw [hTail] at ih
        by_cases hStyle : (r.style == next.style) = true
        . simp only [hStyle, ↓reduceIte]
          have hAppNonEmp := append_nonempty_left r.text next.text hNotEmp
          cases rest with
          | nil =>
            simp [isNormalized, hAppNonEmp]
          | cons r3 rest' =>
            simp only [isNormalized, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ih ⊢
            have hEq : r.style = next.style := beq_iff_eq.mp hStyle
            rw [hEq]
            exact ⟨⟨hAppNonEmp, ih.1.2⟩, ih.2⟩
        . have hStyleFalse : (r.style == next.style) = false := Bool.eq_false_iff.mpr hStyle
          simp only [hStyleFalse, Bool.false_eq_true, ↓reduceIte]
          have hNe : (r.style != next.style) = true := by
            simp [bne, hStyleFalse]
          simp [isNormalized, hNotEmp, hNe, ih]

theorem normalize_isNormalized (runs : List TextRun) :
    isNormalized (normalize runs) = true :=
  normalizeAux_isNormalized runs

end StyledText

structure NormalizedUrl where
  raw : CleanText
  noTrailingDot : endsWithDotChars raw.chars = false
  validScheme : hasHttpSchemeChars raw.chars = true
  deriving Repr

instance : DecidableEq NormalizedUrl := fun a b =>
  if h1 : a.raw = b.raw then
    isTrue (by cases a; cases b; simp only at h1; subst h1; rfl)
  else
    isFalse (fun hEq => h1 (congrArg NormalizedUrl.raw hEq))

namespace NormalizedUrl

def isDoi (u : NormalizedUrl) : Bool :=
  isDoiUrlChars u.raw.chars

def isValidDoi (u : NormalizedUrl) : Bool :=
  u.isDoi && isValidDoiChars u.raw.chars

def ofString? (s : String) : Option NormalizedUrl :=
  match CleanText.ofString? s with
  | none => none
  | some ct =>
    if hDot : endsWithDotChars ct.chars = false then
      if hScheme : hasHttpSchemeChars ct.chars = true then
        some ⟨ct, hDot, hScheme⟩
      else
        none
    else
      none

def mkUrl (s : String)
    (hClean : isCleanChars s.toList = true := by decide)
    (hDot : endsWithDotChars s.toList = false := by decide)
    (hScheme : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  ⟨⟨s.toList, hClean⟩, hDot, hScheme⟩

end NormalizedUrl

end CampCite.Core
