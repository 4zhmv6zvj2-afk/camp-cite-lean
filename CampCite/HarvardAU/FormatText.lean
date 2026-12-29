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

/-- UNSW minimal sentence case: first word capitalized; words after `: ` stay lowercase unless proper noun/acronym/preserved. -/
private def renderTokMinimal (preserveCase isFirst : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w =>
    if preserveCase then w
    else if isFirst then Title.capitalizeClean w
    else Title.lowerClean w
  | .properNoun w | .acronym w | .quotedSpan w | .punct w => w

private def joinTokensMinimal (preserveCase : Bool) (toks : List TitleToken) : CleanText :=
  let rec collect (firstWord hasPrev prevOpen inDQuote : Bool) (revAcc : List CleanText) :
      List TitleToken → List CleanText
    | [] => revAcc
    | tok :: rest =>
      let piece := renderTokMinimal preserveCase firstWord tok
      let isDQ := Title.isStraightDoubleQuote tok
      let addSpace :=
        if isDQ && inDQuote then false
        else hasPrev && Title.needsLeadingSpace prevOpen tok
      let revAcc' := if addSpace then piece :: ct " " :: revAcc else piece :: revAcc
      let nextFirst := match tok with | .punct _ => firstWord | _ => false
      let nextOpen :=
        if isDQ then !inDQuote
        else match tok with | .punct p => Title.isOpeningPunct p.chars | _ => false
      let nextInDQ := if isDQ then !inDQuote else inDQuote
      collect nextFirst true nextOpen nextInDQ revAcc' rest
  let revPieces := collect true false false false [] (toks.filterMap Title.normalizeToken)
  revPieces.foldl (fun acc x => CleanText.append x acc) CleanText.empty

def renderTitleMinimal (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (joinTokensMinimal preserveCase wt.tokens)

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
    CleanText.intercalate (ct "-") (go 0 parts)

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
    CleanText.intercalate (ct " ") (mapWords true words)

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
    CleanText.intercalate (ct " ") (mapWords true words)

private def isStackedInitialsToken (cs : List Char) : Bool :=
  let n := cs.length
  if n < 2 || n > 5 || !cs.all isAsciiUpper then false
  else if n == 2 then true
  else !cs.any (fun c => c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U' || c == 'Y')

private def firstLetterUpper? (cs : List Char) : Option CleanText :=
  match cs.find? isLetterChar with
  | none => none
  | some c =>
    let u := Title.asciiToUpper c
    CleanText.ofChars? [u]

private def expandWordToInitials (w : CleanText) : List CleanText :=
  if w.chars.any isDashChar then
    let norm := normalizeToAsciiHyphens w
    let parts := splitOnCharClean '-' true norm
    let letters := parts.filterMap fun p => firstLetterUpper? p.chars
    if letters.isEmpty then [] else [CleanText.intercalate (ct "-") letters]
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
  CleanText.concat (extractInitialTokens givenName)

/-- UNSW in-text disambiguation spaced undotted initials (`A K`, `J A`, `J-P`). -/
def formatInitialsSpaced (givenName : CleanText) : CleanText :=
  CleanText.intercalate (ct " ") (extractInitialTokens givenName)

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

/-- Percent-encode `<` and `>` before wrapping a URL in UNSW `<URL>`. -/
def encodeAngleBracketsUrl (u : CleanText) : CleanText :=
  ⟨u.chars.flatMap encodeAngleChar, encodeAngleChars_clean u.chars u.clean⟩

/-- Strip DOI URL/label prefixes to emit bare `10.xxxx/...` for UNSW `DOI:10.xxxx/...`. -/
def displayDoiClean (raw : CleanText) : CleanText :=
  let low := raw.chars.map Title.asciiToLower
  let dropN :=
    if listHasPrefix low "https://doi.org/".toList then 16
    else if listHasPrefix low "https://dx.doi.org/".toList then 19
    else if listHasPrefix low "http://dx.doi.org/".toList then 18
    else if listHasPrefix low "http://doi.org/".toList then 15
    else if listHasPrefix low "doi:".toList then 4
    else 0
  if dropN == 0 then raw
  else ⟨raw.chars.drop dropN, isCleanChars_drop dropN raw.chars raw.clean⟩

end CampCite.HarvardAU.FormatText
