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

private def isLetterChar (c : Char) : Bool :=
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

def capitalizeFirstChar (t : CleanText) : CleanText :=
  match h : t.chars with
  | [] => t
  | c :: cs =>
    if isAsciiLower c then
      ⟨Title.asciiToUpper c :: cs, by
        have hClean := t.clean
        rw [h] at hClean
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
        have hUp : (!isForbiddenControl (Title.asciiToUpper c)) = true := by
          unfold Title.asciiToUpper
          split <;> first | rfl | (rw [hClean.1]; rfl)
        simp only [isCleanChars, List.all_cons, hUp, hClean.2, Bool.and_self]⟩
    else t

private def isAllUpperWord (cs : List Char) : Bool :=
  let letters := cs.filter isAsciiAlpha
  !letters.isEmpty && letters.all isAsciiUpper

private def hasInternalUpper (cs : List Char) : Bool :=
  match cs with
  | [] | [_] => false
  | _ :: rest => rest.any isAsciiUpper

private def isAcronymOrMixed (cs : List Char) : Bool :=
  let uppers := cs.filter isAsciiUpper
  match cs with
  | [] => false
  | c :: rest => uppers.length >= 2 || (rest.any isAsciiUpper && !isAsciiUpper c)

private def isSubtitleHardBreak (c : Char) : Bool :=
  c == ':' || c == '?' || c == '!' || c == '—'

private def unswMinorWords : List (List Char) :=
  ["a", "an", "and", "as", "at", "but", "by", "for", "from", "if", "in", "into",
   "nor", "of", "off", "on", "or", "over", "per", "so", "the", "to", "up", "via",
   "with", "yet"].map String.toList

private def preservePlainWord : TitleToken → TitleToken
  | .plainWord w => .properNoun w
  | tok => tok

/-- UNSW minimal sentence case via `Core.WorkTitle.renderSentenceCase` (keeps words after `: ` lowercase). -/
def renderTitleMinimal (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  let wt' : WorkTitle :=
    if preserveCase then { tokens := wt.tokens.map preservePlainWord } else wt
  wt'.renderSentenceCase

private def maximalCasePart (capNow : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  let letters := w.chars.filter isAsciiAlpha
  if isAllUpperWord w.chars then
    if !capNow && unswMinorWords.contains low.chars then low
    else if letters.length <= 4 then w
    else Title.capitalizeClean w
  else if hasInternalUpper w.chars then w
  else if capNow || !unswMinorWords.contains low.chars then capitalizeFirstChar w
  else low

private def maximalCaseWord (capNow : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then maximalCasePart capNow w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | [last] => [maximalCasePart (if idx == 0 then capNow else true) last]
      | p :: rest =>
        maximalCasePart (if idx == 0 then capNow else false) p :: go (idx + 1) rest
    intercalateCleanLinear (ct "-") (go 0 parts)

/-- UNSW maximal (Title) case for journal and newspaper titles. -/
def renderContainerTitleMaximal (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripStrayTrailingPeriod c.text
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (capNext : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let isLast := ws.isEmpty
        let nextCap := match w.chars.getLast? with
          | some ch => isSubtitleHardBreak ch
          | none => false
        maximalCaseWord (capNext || isLast || nextCap) w :: mapWords nextCap ws
    intercalateCleanLinear (ct " ") (mapWords true words)

/-- UNSW minimal sentence case for edited book container titles (keeps word after `: ` lowercase). -/
def renderContainerTitleMinimal (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripStrayTrailingPeriod c.text
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (isFirst : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let rendered :=
          if isAcronymOrMixed w.chars then w
          else if isFirst then Title.capitalizeClean w
          else Title.lowerClean w
        rendered :: mapWords false ws
    intercalateCleanLinear (ct " ") (mapWords true words)

private def isStackedInitialsToken (cs : List Char) : Bool :=
  let n := cs.length
  if n < 2 || n > 5 || !cs.all isAsciiUpper then false
  else if n == 2 then true
  else !cs.any (fun c => c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U' || c == 'Y')

private def firstLetterUpper? (cs : List Char) : Option CleanText :=
  match cs.find? isLetterChar with
  | none => none
  | some c => CleanText.ofChars? [Title.asciiToUpper c]

private def expandWordToInitials (w : CleanText) : List CleanText :=
  if w.chars.any isDashChar then
    let norm := normalizeToAsciiHyphens w
    let parts := splitOnCharClean '-' true norm
    let letters := parts.filterMap fun p => firstLetterUpper? p.chars
    if letters.isEmpty then [] else [intercalateCleanLinear (ct "-") letters]
  else if w.chars.contains '.' then
    let pieces := splitOnCharClean '.' true w
    pieces.flatMap fun p =>
      if isStackedInitialsToken p.chars then
        p.chars.filterMap (fun c => CleanText.ofChars? [c])
      else
        match firstLetterUpper? p.chars with
        | some l => [l]
        | none => []
  else if isStackedInitialsToken w.chars then
    w.chars.filterMap (fun c => CleanText.ofChars? [c])
  else
    match firstLetterUpper? w.chars with
    | some l => [l]
    | none => []

def extractInitialTokens (givenName : CleanText) : List CleanText :=
  (splitWordsClean givenName).flatMap expandWordToInitials

/-- UNSW reference-list undotted stacked initials (`G`, `SR`, `J-P`). -/
def formatInitialsStacked (givenName : CleanText) : CleanText :=
  concatCleanLinear (extractInitialTokens givenName)

/-- UNSW in-text disambiguation spaced undotted initials (`A K`, `J A`, `J-P`). -/
def formatInitialsSpaced (givenName : CleanText) : CleanText :=
  intercalateCleanLinear (ct " ") (extractInitialTokens givenName)

private def encodeAngleChar (c : Char) : List Char :=
  if c == '<' then ['%', '3', 'C']
  else if c == '>' then ['%', '3', 'E']
  else [c]

private theorem encodeAngleChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isCleanChars (encodeAngleChar c) = true := by
  unfold encodeAngleChar
  split
  . decide
  . split
    . decide
    . simp only [isCleanChars, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true']
      exact h

private theorem encodeAngleChars_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.flatMap encodeAngleChar) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.flatMap_cons, isCleanChars_append, Bool.and_eq_true]
    exact ⟨encodeAngleChar_clean c h.1, ih h.2⟩

def encodeAngleBracketsUrl (u : CleanText) : CleanText :=
  ⟨u.chars.flatMap encodeAngleChar, encodeAngleChars_clean u.chars u.clean⟩

def displayDoiClean (raw : CleanText) : CleanText :=
  let low := raw.chars.map Title.asciiToLower
  let dropN :=
    match stripDoiPrefixChars low with
    | some rest => low.length - rest.length
    | none => if listHasPrefix low "doi:".toList then 4 else 0
  if dropN == 0 then raw
  else ⟨raw.chars.drop dropN, isCleanChars_drop dropN raw.chars raw.clean⟩

def stripBracketsClean (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  let stripped :=
    let cs := t1.chars.dropWhile (fun c => c == '[' || c == ']' || isUnicodeWhitespace c)
    let rev := cs.reverse.dropWhile (fun c => c == '[' || c == ']' || isUnicodeWhitespace c)
    rev.reverse
  match CleanText.ofChars? stripped with
  | some c => Title.trimCollapseClean c
  | none => CleanText.empty

def sameEntity (a b : CleanText) : Bool :=
  if a.isEmpty || b.isEmpty then false
  else foldSortChars (stripTrailingDotClean a).chars == foldSortChars (stripTrailingDotClean b).chars

private def startsWithUR (cs : List Char) : Bool :=
  match cs with
  | c :: '/' :: _ => c == 'u' || c == 'U' || c == 'r' || c == 'R'
  | _ => false

/-- Normalize a social-media or AV handle without double `@`, preserving `u/`, `r/`, and spaced names. -/
def normalizeHandleUNSW (raw : CleanText) : Option CleanText :=
  let t0 := Title.trimCollapseClean raw
  let t1 :=
    if t0.chars.head? == some '[' && t0.chars.getLast? == some ']' then
      stripBracketsClean t0
    else t0
  if t1.isEmpty then none
  else if startsWithUR t1.chars then some t1
  else if t1.chars.contains ' ' && t1.chars.head? != some '@' then some t1
  else
    let strippedChars := (t1.chars.dropWhile (fun c => c == '@')).dropWhile isUnicodeWhitespace
    match CleanText.ofChars? strippedChars with
    | none => none
    | some s =>
      let s' := Title.trimCollapseClean s
      if s'.isEmpty then none
      else if startsWithUR s'.chars then some s'
      else some (CleanText.append (ct "@") s')

private def isSemverDigitGroup (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length <= 4 && cs.all isAsciiDigit

private def isPrereleaseTag (cs : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  let tags := ["alpha", "beta", "rc", "dev", "pre"].map String.toList
  tags.any fun tag =>
    if low == tag then true
    else if listHasPrefix low tag then
      match low.drop tag.length with
      | '.' :: rest | '-' :: rest => isSemverDigitGroup rest
      | _ => false
    else false

private def isSemverBody (cs : List Char) : Bool :=
  let (core, preOpt) :=
    match cs.span (fun c => c != '-') with
    | (a, '-' :: b) => (a, some b)
    | (a, _) => (a, none)
  let rec splitDots (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | '.' :: rest => splitDots [] (cur.reverse :: acc) rest
    | c :: rest => splitDots (c :: cur) acc rest
  let parts := splitDots [] [] core
  let partsOk := !parts.isEmpty && parts.length <= 5 && parts.all isSemverDigitGroup
  let preOk := match preOpt with
    | none => true
    | some pre => isPrereleaseTag pre
  partsOk && preOk

private def isLeadingVersionWord (cs : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  let checkPref (p : List Char) : Bool :=
    listHasPrefix low p &&
    match low.drop p.length with
    | [] => true
    | c :: _ => !isAsciiAlpha c && !isAsciiDigit c
  checkPref "versions".toList || checkPref "version".toList

/-- Format a software/dataset version label in UNSW lowercase form (`version 4.3.1`). -/
def formatVersionUNSW? (v : CleanText) : Option CleanText :=
  let t := Title.trimCollapseClean v
  if t.isEmpty then none
  else if isLeadingVersionWord t.chars then
    match t.chars with
    | c :: rest =>
      match CleanText.ofChars? (Title.asciiToLower c :: rest) with
      | some c' => some c'
      | none => some t
    | [] => none
  else
    match t.chars with
    | 'v' :: rest =>
      if isSemverBody rest then
        match CleanText.ofChars? rest with
        | some r => some (CleanText.append (ct "version ") r)
        | none => some t
      else some t
    | 'V' :: rest =>
      if isSemverBody rest then some (CleanText.append (ct "version ") t)
      else some t
    | cs =>
      if isSemverBody cs then some (CleanText.append (ct "version ") t)
      else some t

end CampCite.HarvardAU.FormatText
