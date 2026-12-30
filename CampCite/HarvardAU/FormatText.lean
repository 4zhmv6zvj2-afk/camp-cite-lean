import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatChars

namespace CampCite.HarvardAU.FormatText

open CampCite.Core

def capitalizeFirstChar (t : CleanText) : CleanText :=
  match h : t.chars with
  | [] => t
  | c :: cs =>
    let u := unicodeToUpper c
    if u == c then t
    else
      ⟨u :: cs, by
        have hClean := t.clean
        rw [h] at hClean
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
        have hu : isForbiddenControl u = false := unicodeToUpper_clean c hClean.1
        simp only [isCleanChars, List.all_cons, hu, hClean.2, Bool.not_false, Bool.and_self]⟩

private def isAllUpperWord (cs : List Char) : Bool :=
  let letters := cs.filter isAsciiAlpha
  !letters.isEmpty && letters.all isAsciiUpper

private def hasInternalUpper (cs : List Char) : Bool :=
  match cs with
  | [] | [_] => false
  | _ :: rest => rest.any isAsciiUpper

def capitalizeFirstPreserveBrand (t : CleanText) : CleanText :=
  let firstWord := t.chars.takeWhile (fun c => !isUnicodeWhitespace c)
  if hasInternalUpper firstWord then t else capitalizeFirstChar t

private def isAcronymOrMixedSegment (cs : List Char) : Bool :=
  let uppers := cs.filter isAsciiUpper
  match cs with
  | [] => false
  | c :: rest => uppers.length >= 2 || (rest.any isAsciiUpper && !isAsciiUpper c)

private def isStandalonePronounI (cs : List Char) : Bool :=
  let trimmed := (cs.dropWhile (fun c => c == '\'' || c == '"')).reverse.dropWhile
    (fun c => c == ':' || c == ',' || c == '.' || c == ';' || c == '!' || c == '?' ||
              c == '\'' || c == '"')
  trimmed == ['I']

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
  stripStrayTrailingPeriod wt'.renderSentenceCase

private def maximalCasePart (capNow : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  let letters := w.chars.filter isAsciiAlpha
  if isAllUpperWord w.chars then
    if !capNow && unswMinorWords.contains low.chars then low
    else if letters.length >= 2 then w
    else capitalizeFirstChar w
  else if hasInternalUpper w.chars then w
  else if capNow || !unswMinorWords.contains low.chars then capitalizeFirstChar w
  else low

private def mapDelimClean (sep : Char) (fn : Bool → CleanText → CleanText)
    (capFirst : Bool) (t : CleanText) : CleanText :=
  if !t.chars.contains sep then fn capFirst t
  else
    let parts := splitOnCharClean sep false t
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | p :: rest => fn (capFirst && idx == 0) p :: go (idx + 1) rest
    intercalateCleanLinear (if sep == '/' then ct "/" else ct "-") (go 0 parts)

private def maximalCaseHyphenWord (capNow : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then maximalCasePart capNow w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | [last] =>
        let cap := (if idx == 0 then capNow else true) || (last.chars.filter isAsciiAlpha).length == 1
        [maximalCasePart cap last]
      | p :: rest =>
        let cap := (if idx == 0 then capNow else false) || (p.chars.filter isAsciiAlpha).length == 1
        maximalCasePart cap p :: go (idx + 1) rest
    intercalateCleanLinear (ct "-") (go 0 parts)

private def maximalCaseWord (capNow : Bool) (w : CleanText) : CleanText :=
  mapDelimClean '/' maximalCaseHyphenWord capNow w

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

private def minimalCaseSegment (capSeg : Bool) (seg : CleanText) : CleanText :=
  if isStandalonePronounI seg.chars || isAcronymOrMixedSegment seg.chars then seg
  else if capSeg then capitalizeFirstChar (Title.lowerClean seg)
  else Title.lowerClean seg

private def minimalCaseWord (capFirst : Bool) (w : CleanText) : CleanText :=
  mapDelimClean '/' (mapDelimClean '-' minimalCaseSegment) capFirst w

/-- UNSW minimal sentence case for edited book container titles (keeps word after `: ` lowercase). -/
def renderContainerTitleMinimal (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripStrayTrailingPeriod c.text
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (isFirst : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws => minimalCaseWord isFirst w :: mapWords false ws
    intercalateCleanLinear (ct " ") (mapWords true words)

private def isStackedInitialsToken (cs : List Char) : Bool :=
  let n := cs.length
  if n < 2 || n > 5 || !cs.all isAsciiUpper then false
  else if n == 2 then true
  else !cs.any (fun c => c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U' || c == 'Y')

private def firstLetterUpper? (cs : List Char) : Option CleanText :=
  match cs.find? isLetterChar with
  | none => none
  | some c => CleanText.ofChars? [unicodeToUpper c]

private def isCjkIdeographOrSyllable (c : Char) : Bool :=
  let n := c.toNat
  (0x3040 <= n && n <= 0x30FF) ||
  (0x3400 <= n && n <= 0x4DBF) ||
  (0x4E00 <= n && n <= 0x9FFF) ||
  (0xAC00 <= n && n <= 0xD7AF) ||
  (0xF900 <= n && n <= 0xFAFF)

private def expandWordToInitials (w : CleanText) : List CleanText :=
  if w.chars.any isCjkIdeographOrSyllable then
    let cleaned := stripStrayTrailingPeriod w
    if cleaned.isEmpty then [] else [cleaned]
  else if w.chars.any isDashChar then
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

def cleanGenre? (raw : Option CleanText) : Option CleanText :=
  raw.bind fun g =>
    let t := stripStrayTrailingPeriod (stripBracketsClean (stripStrayTrailingPeriod g))
    if t.isEmpty then none else some t

def cleanGenre (raw : Option CleanText) (defaultLabel : CleanText) : CleanText :=
  (cleanGenre? raw).getD defaultLabel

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

private def stripLeadingVersionWords (fuel : Nat) (cs : List Char) :
    Option (List Char × List Char × Bool) :=
  let rec go (f : Nat) (cur : List Char) (firstWord : Option (List Char))
      (hasWs : Bool) : Option (List Char × List Char × Bool) :=
    match f with
    | 0 => firstWord.map fun w => (w, cur, hasWs)
    | f' + 1 =>
      let lowHead := (cur.take 10).map Title.asciiToLower
      let step (p : List Char) : Option (List Char × Bool × List Char) :=
        if listHasPrefix lowHead p then
          match lowHead.drop p.length with
          | [] => some (p, false, [])
          | c :: _ =>
            if !isAsciiAlpha c && !isAsciiDigit c then
              let after := cur.drop p.length
              let ws := after.head?.map isUnicodeWhitespace == some true
              some (p, ws, after.dropWhile isUnicodeWhitespace)
            else none
        else none
      match (step "version".toList).orElse (fun _ => step "versions".toList) with
      | some (p, ws, tail) => go f' tail (some (firstWord.getD p)) (hasWs || ws)
      | none => firstWord.map fun w => (w, cur, hasWs)
  go fuel cs none false

/-- Format a software/dataset version label in UNSW lowercase form (`version 4.3.1`). -/
def formatVersionUNSW? (v : CleanText) : Option CleanText :=
  let t := Title.trimCollapseClean v
  if t.isEmpty then none
  else
    match stripLeadingVersionWords (t.chars.length + 1) t.chars with
    | some (word, tail, hasWs) =>
      let sep := if !tail.isEmpty && hasWs then [' '] else []
      match CleanText.ofChars? (word ++ sep ++ tail) with
      | some c' => some c'
      | none => some t
    | none =>
      match t.chars with
      | 'v' :: rest | 'V' :: rest =>
        if isSemverBody rest then
          match CleanText.ofChars? rest with
          | some r => some (CleanText.append (ct "version ") r)
          | none => some t
        else some t
      | cs =>
        if isSemverBody cs then some (CleanText.append (ct "version ") t)
        else some t

end CampCite.HarvardAU.FormatText
