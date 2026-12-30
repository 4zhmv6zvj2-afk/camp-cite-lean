import CampCite.Core
import CampCite.APA7.Section

namespace CampCite.APA7.FormatCommon

open CampCite.Core

def isClosingDoubleQuote (c : Char) : Bool :=
  c == '"' || c == '”'

def endsWithClosingDoubleQuote (t : CleanText) : Bool :=
  match t.chars.getLast? with
  | some c => isClosingDoubleQuote c
  | none => false

theorem isCleanChars_reverse_eq (cs : List Char) :
    isCleanChars cs.reverse = isCleanChars cs := by
  simp [isCleanChars, List.all_reverse]

private def stripTrailingNoiseRev (stripDot : Bool) (cs : List Char) : List Char :=
  cs.dropWhile fun c =>
    c == ',' || c == ':' || c == ';' || isUnicodeWhitespace c || (stripDot && c == '.')

private def stripTrailingDotNoiseRev (cs : List Char) : List Char :=
  cs.dropWhile fun c =>
    c == '.' || c == ',' || c == ':' || c == ';' || isUnicodeWhitespace c

private theorem stripTrailingDotNoiseRev_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (stripTrailingDotNoiseRev cs) = true :=
  Title.isCleanChars_dropWhile _ cs h

private def finishCollapseDot (rest : List Char) : List Char :=
  match stripTrailingDotNoiseRev rest with
  | [] => ['.']
  | c :: r =>
    if c == '?' || c == '!' then c :: r
    else '.' :: c :: r

private theorem finishCollapseDot_clean (rest : List Char) (h : isCleanChars rest = true) :
    isCleanChars (finishCollapseDot rest) = true := by
  unfold finishCollapseDot
  have hRest := stripTrailingDotNoiseRev_clean rest h
  have hDot : (!isForbiddenControl '.') = true := by decide
  match hS : stripTrailingDotNoiseRev rest with
  | [] =>
    simp only [isCleanChars, List.all_cons, List.all_nil, hDot, Bool.and_self]
  | c :: r =>
    rw [hS] at hRest
    dsimp only
    split
    case isTrue => exact hRest
    case isFalse => simp only [isCleanChars, List.all_cons, hDot, Bool.true_and]; exact hRest

private def collapseTermRev (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | [c] => if c == '.' then ['.'] else [c]
  | c1 :: c2 :: rest =>
    if c1 == '.' then finishCollapseDot (c2 :: rest)
    else if isClosingDoubleQuote c1 && c2 == '.' then c1 :: finishCollapseDot rest
    else cs

private theorem collapseTermRev_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (collapseTermRev cs) = true := by
  unfold collapseTermRev
  match cs with
  | [] => exact h
  | [c] =>
    dsimp only
    split
    case isTrue => decide
    case isFalse => exact h
  | c1 :: c2 :: rest =>
    dsimp only
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    split
    case isTrue =>
      exact finishCollapseDot_clean (c2 :: rest) (by simp only [isCleanChars, List.all_cons, h.2.1, h.2.2, Bool.and_self])
    case isFalse =>
      split
      case isTrue =>
        simp only [isCleanChars, List.all_cons, h.1, Bool.true_and]
        exact finishCollapseDot_clean rest h.2.2
      case isFalse =>
        simp only [isCleanChars, List.all_cons, h.1, h.2.1, h.2.2, Bool.and_self]

def collapseTerminalPunctClean (t : CleanText) : CleanText :=
  ⟨(collapseTermRev t.chars.reverse).reverse, by
    rw [isCleanChars_reverse_eq]
    apply collapseTermRev_clean
    rw [isCleanChars_reverse_eq]
    exact t.clean⟩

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

def stripTrailingCommasClean (t : CleanText) : CleanText :=
  let rev := stripTrailingNoiseRev false t.chars.reverse
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile _ _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

def stripTrailingCommasAndDotsClean (t : CleanText) : CleanText :=
  let rev := stripTrailingNoiseRev true t.chars.reverse
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile _ _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

def stripTrailingCommasAndCollapseDots (t : CleanText) : CleanText :=
  collapseTerminalPunctClean (stripTrailingCommasClean t)

def hasUpperAscii (cs : List Char) : Bool :=
  cs.any fun c => 'A' <= c && c <= 'Z'

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isAsciiUpper (c : Char) : Bool :=
  'A' <= c && c <= 'Z'

private def isAllUpperWord (cs : List Char) : Bool :=
  let letters := cs.filter isAsciiAlpha
  !letters.isEmpty && letters.all isAsciiUpper

private def hasInternalUpper (cs : List Char) : Bool :=
  match cs with
  | [] | [_] => false
  | _ :: rest => rest.any isAsciiUpper

def capitalizeFirstChar (t : CleanText) : CleanText :=
  match h : t.chars with
  | [] => t
  | c :: cs =>
    if 'a' <= c && c <= 'z' then
      ⟨Title.asciiToUpper c :: cs, by
        have hClean := t.clean
        rw [h] at hClean
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
        have hUp : (!isForbiddenControl (Title.asciiToUpper c)) = true := by
          unfold Title.asciiToUpper
          split <;> first | rfl | (rw [hClean.1]; rfl)
        simp only [isCleanChars, List.all_cons, hUp, hClean.2, Bool.and_self]⟩
    else t

private def isInitialLetterChar (c : Char) : Bool :=
  isAsciiAlpha c ||
  (c.toNat >= 0xC0 && c != '–' && c != '—' && c != '‐' && c != '‑' && c != '’' && c != '”')

private def spaceDottedInitialsChars : List Char → List Char
  | [] => []
  | [c] => [c]
  | c1 :: c2 :: rest =>
    if c1 == '.' && isInitialLetterChar c2 then
      c1 :: ' ' :: spaceDottedInitialsChars (c2 :: rest)
    else
      c1 :: spaceDottedInitialsChars (c2 :: rest)

private theorem spaceDottedInitialsChars_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (spaceDottedInitialsChars cs) = true := by
  match cs with
  | [] => rfl
  | [c] => exact h
  | c1 :: c2 :: rest =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    have hTail : isCleanChars (c2 :: rest) = true := by
      simp only [isCleanChars, List.all_cons, h.2.1, h.2.2, Bool.and_self]
    have ih := spaceDottedInitialsChars_clean (c2 :: rest) hTail
    unfold spaceDottedInitialsChars
    split
    . have hSp : (!isForbiddenControl ' ') = true := by decide
      simp only [isCleanChars, List.all_cons, h.1, hSp, Bool.true_and]
      exact ih
    . simp only [isCleanChars, List.all_cons, h.1, Bool.true_and]
      exact ih
termination_by cs.length

def spaceDottedInitialsClean (t : CleanText) : CleanText :=
  ⟨spaceDottedInitialsChars t.chars, spaceDottedInitialsChars_clean t.chars t.clean⟩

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
  splitOnCharClean ' ' true t

/-- APA 7th §6.17: sentence case capitalizes first word, proper nouns/acronyms, and word after subtitle punctuation. -/
private def isSubtitleBreakChar (c : Char) : Bool :=
  c == ':' || c == '?' || c == '!' || c == '.'

private def isSubtitleBreak : List Char → Bool
  | [c] => isSubtitleBreakChar c
  | _ => false

private def isHardSubtitleBreakChar (c : Char) : Bool :=
  c == ':' || c == '?' || c == '!'

private def commonAbbrevs : List (List Char) :=
  ["cf", "vs", "dr", "mr", "ms", "mrs", "prof", "st", "etc",
   "fig", "figs", "eq", "approx", "ca", "viz", "ibid", "vol",
   "pp", "eds", "jr", "sr"].map String.toList

private def isAbbrevStem (prevLower : Option (List Char)) (stemLower : List Char) : Bool :=
  match stemLower with
  | [] => true
  | [c] => isAsciiAlpha c
  | _ =>
    (stemLower.contains '.' && stemLower.any isAsciiAlpha &&
      stemLower.all (fun c => isAsciiAlpha c || c == '.')) ||
    (prevLower == some ['e', 't'] && stemLower == ['a', 'l']) ||
    commonAbbrevs.contains stemLower

private def isWordEmDash (cs : List Char) : Bool :=
  cs.reverse.head? == some '—'

private def startsWithAsciiUpper (t : CleanText) : Bool :=
  match t.chars with
  | c :: _ => isAsciiUpper c
  | [] => false

private def isWordSubtitleBreak (prevLower : Option (List Char)) (cs : List Char) : Bool :=
  match cs.reverse with
  | [] => false
  | last :: revStem =>
    if isHardSubtitleBreakChar last then true
    else if last == '.' then
      !isAbbrevStem prevLower (revStem.reverse.map Title.asciiToLower)
    else false

private def apaMinorWords : List (List Char) :=
  ["a", "an", "and", "as", "at", "but", "by", "for", "if", "in", "nor",
   "of", "off", "on", "or", "per", "so", "the", "to", "up", "via", "yet"].map String.toList

private def titleCasePart (capNow isMiddle : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  if isMiddle && apaMinorWords.contains low.chars then low
  else if capNow || w.chars.length >= 4 || !apaMinorWords.contains low.chars then
    Title.capitalizeClean w
  else low

private def titleCaseWord (capNow : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then titleCasePart capNow false w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | [last] => [titleCasePart (if idx == 0 then capNow else true) false last]
      | p :: rest =>
        let isMid := idx > 0
        titleCasePart (if idx == 0 then capNow else false) isMid p :: go (idx + 1) rest
    CleanText.intercalate (ct "-") (go 0 parts)

private def renderTokAPA (titleCase preserveCase capNow : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w =>
    if preserveCase then w
    else if titleCase then titleCaseWord capNow w
    else if capNow then Title.capitalizeClean w else Title.lowerClean w
  | .properNoun w | .acronym w | .quotedSpan w | .punct w => w

private def isTitleCapLookahead : List TitleToken → Bool
  | [] => true
  | .punct p :: _ => isSubtitleBreak p.chars
  | _ => false

private def isTrailingSingleLetter (w : CleanText) (rest : List TitleToken) : Bool :=
  match w.chars with
  | [_] => isTitleCapLookahead rest
  | [_, c] => isSubtitleBreakChar c
  | _ => false

private def joinTokensAPA (titleCase preserveCase : Bool) (toks : List TitleToken) : CleanText :=
  let rec collect (capNext afterEmDash hasPrev prevOpen inDQuote inSQuote : Bool)
      (prev2 prev1 : Option (List Char)) (revAcc : List CleanText) :
      List TitleToken → List CleanText
    | [] => revAcc
    | tok :: rest =>
      let keepUpperAfterDash :=
        !preserveCase && !titleCase && afterEmDash && match tok with
          | .plainWord w => startsWithAsciiUpper w
          | _ => false
      let capNow :=
        capNext || (titleCase && afterEmDash) || keepUpperAfterDash ||
        (titleCase && match tok with
          | .plainWord w => isTrailingSingleLetter w rest
          | _ => false)
      let piece := renderTokAPA titleCase preserveCase capNow tok
      let isDQ := Title.isStraightDoubleQuote tok
      let isSQ := Title.isStraightSingleQuote tok
      let addSpace :=
        if (isDQ && inDQuote) || (isSQ && inSQuote) then false
        else hasPrev && Title.needsLeadingSpace prevOpen tok
      let revAcc' :=
        if addSpace then piece :: ct " " :: revAcc
        else piece :: revAcc
      let nextCap :=
        match tok with
        | .punct p =>
          if p.chars == ['.'] then
            match prev1 with
            | some w1 => !isAbbrevStem prev2 w1
            | none => true
          else if isSubtitleBreak p.chars then true else capNext
        | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
          isWordSubtitleBreak prev1 w.chars
      let nextAfterEmDash :=
        match tok with
        | .punct p => p.chars == ['—']
        | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
          isWordEmDash w.chars
      let (nextPrev2, nextPrev1) :=
        match tok with
        | .punct _ => (none, none)
        | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
          (prev1, some (w.chars.map Title.asciiToLower))
      let nextOpen :=
        if isDQ then !inDQuote
        else if isSQ then !inSQuote
        else match tok with
          | .punct p => Title.isOpeningPunct p.chars
          | _ => false
      let nextInDQ := if isDQ then !inDQuote else inDQuote
      let nextInSQ := if isSQ then !inSQuote else inSQuote
      collect nextCap nextAfterEmDash true nextOpen nextInDQ nextInSQ nextPrev2 nextPrev1 revAcc' rest
  let revPieces := collect true false false false false false none none [] (toks.filterMap Title.normalizeToken)
  revPieces.foldl (fun acc x => CleanText.append x acc) CleanText.empty

def renderTitleSentence (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (joinTokensAPA false preserveCase wt.tokens)

def renderTitleCase (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (joinTokensAPA true false wt.tokens)

private def containerCasePart (capNow isMiddle : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  let letters := w.chars.filter isAsciiAlpha
  if isAllUpperWord w.chars then
    if !capNow && apaMinorWords.contains low.chars then low
    else if letters.length <= 4 then w
    else Title.capitalizeClean w
  else if hasInternalUpper w.chars then w
  else if isMiddle && apaMinorWords.contains low.chars then low
  else if !capNow && apaMinorWords.contains low.chars then low
  else if capNow || w.chars.length >= 4 || !apaMinorWords.contains low.chars then
    capitalizeFirstChar w
  else w

private def containerCaseWord (capNow : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then containerCasePart capNow false w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | [last] => [containerCasePart (if idx == 0 then capNow else true) false last]
      | p :: rest =>
        let isMid := idx > 0
        containerCasePart (if idx == 0 then capNow else false) isMid p :: go (idx + 1) rest
    CleanText.intercalate (ct "-") (go 0 parts)

def renderContainerTitle (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripTrailingCommasAndDotsClean (collapseTerminalPunctClean (Title.trimCollapseClean c.text))
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (prevLower : Option (List Char)) (capNext : Bool) :
        List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let isLast := ws.isEmpty
        let nextCap := isWordSubtitleBreak prevLower w.chars || isWordEmDash w.chars
        let rendered := containerCaseWord (capNext || isLast || nextCap) w
        rendered :: mapWords (some (w.chars.map Title.asciiToLower)) nextCap ws
    CleanText.intercalate (ct " ") (mapWords none true words)

private def isAcronymOrMixed (cs : List Char) : Bool :=
  let uppers := cs.filter (fun c => 'A' <= c && c <= 'Z')
  match cs with
  | [] => false
  | c :: rest =>
    uppers.length >= 2 || (rest.any (fun x => 'A' <= x && x <= 'Z') && !('A' <= c && c <= 'Z'))

def renderTextSentence (preserveCase : Bool) (t : CleanText) : CleanText :=
  let trimmed := stripTrailingCommasAndDotsClean (collapseTerminalPunctClean (Title.trimCollapseClean t))
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (prevLower : Option (List Char)) (capNext afterEmDash : Bool) :
        List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let rendered :=
          if isAcronymOrMixed w.chars then w
          else if capNext || (afterEmDash && startsWithAsciiUpper w) then Title.capitalizeClean w
          else Title.lowerClean w
        let nextCap := isWordSubtitleBreak prevLower w.chars
        let nextAfterDash := isWordEmDash w.chars
        rendered :: mapWords (some (w.chars.map Title.asciiToLower)) nextCap nextAfterDash ws
    CleanText.intercalate (ct " ") (mapWords none true false words)

def renderContainerSentence (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  renderTextSentence preserveCase c.text

end CampCite.APA7.FormatCommon
