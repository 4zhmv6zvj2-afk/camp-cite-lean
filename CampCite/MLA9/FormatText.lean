import CampCite.Core
import CampCite.MLA9.Section

namespace CampCite.MLA9.FormatText

open CampCite.Core

inductive MLASegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  deriving DecidableEq, Repr

def segmentToRun : MLASegment → TextRun
  | .plain t => StyledText.plainRun t
  | .italic t => StyledText.italicRun t

def renderSegments (segs : List MLASegment) : StyledText :=
  StyledText.normalize (segs.map segmentToRun)

private theorem isCleanChars_flatMap_chars (xs : List CleanText) :
    isCleanChars (xs.flatMap CleanText.chars) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, isCleanChars_append, x.clean, ih, Bool.and_self]

def concatCleanLinear (xs : List CleanText) : CleanText :=
  ⟨xs.flatMap CleanText.chars, isCleanChars_flatMap_chars xs⟩

def intersperseClean (sep : CleanText) : List CleanText → List CleanText
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: intersperseClean sep xs

def intercalateCleanLinear (sep : CleanText) (xs : List CleanText) : CleanText :=
  concatCleanLinear (intersperseClean sep xs)

def isLetterChar (c : Char) : Bool :=
  isAsciiAlpha c ||
  (c.toNat >= 0xC0 && c != '–' && c != '—' && c != '‐' && c != '‑' && c != '’' && c != '”')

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

private def toEnDashChar (c : Char) : Char :=
  if c == '-' then '–' else c

private theorem toEnDashChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (toEnDashChar c) = false := by
  unfold toEnDashChar; split
  . rfl
  . exact h

private theorem map_char_clean (f : Char → Char)
    (hf : ∀ c, isForbiddenControl c = false → isForbiddenControl (f c) = false)
    (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map f) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hf c h.1, ih h.2⟩

def normalizeToEnDashes (t : CleanText) : CleanText :=
  ⟨t.chars.map toEnDashChar, map_char_clean toEnDashChar toEnDashChar_clean t.chars t.clean⟩

def stripTrailingNoise (t : CleanText) : CleanText :=
  stripTrailingWhere isTrailingNoiseChar t

def cleanOptText (vOpt : Option CleanText) : Option CleanText :=
  vOpt.bind fun v =>
    let t := stripTrailingNoise (Title.trimCollapseClean v)
    if t.isEmpty then none else some t

def stripTrailingDotsAndNoise (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => isTrailingNoiseChar c || c == '.') t

def endsWithTerminalPunct (t : CleanText) : Bool :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '.' :: _ | '?' :: _ | '!' :: _ => true
  | '"' :: '.' :: _ | '"' :: '?' :: _ | '"' :: '!' :: _ => true
  | '”' :: '.' :: _ | '”' :: '?' :: _ | '”' :: '!' :: _ => true
  | _ => false

def endsWithQuestionOrBang (t : CleanText) : Bool :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '?' :: _ | '!' :: _ => true
  | _ => false

def appendPeriodSafe (t : CleanText) : CleanText :=
  let body := stripTrailingNoise t
  if body.isEmpty then CleanText.empty
  else if endsWithTerminalPunct body then body
  else CleanText.append body (ct ".")

def segsEndWithTerminalPunct (segs : List MLASegment) : Bool :=
  match segs.reverse.find? (fun s => match s with | .plain t | .italic t => !t.isEmpty) with
  | some (.plain t) | some (.italic t) => endsWithTerminalPunct t
  | none => false

def appendTerminalPeriodSegs (segs : List MLASegment) : List MLASegment :=
  if segs.isEmpty then []
  else if segsEndWithTerminalPunct segs then segs
  else segs ++ [.plain (ct ".")]

def quoteWithPeriod (t : CleanText) : CleanText :=
  let body := stripTrailingNoise t
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then
    concatCleanLinear [ct "\"", body, ct "\""]
  else
    let clean := stripTrailingDotClean body
    concatCleanLinear [ct "\"", clean, ct ".\""]

def quotePlain (t : CleanText) : CleanText :=
  let body := stripTrailingDotsAndNoise t
  if body.isEmpty then CleanText.empty
  else concatCleanLinear [ct "\"", body, ct "\""]

def quoteWithComma (t : CleanText) : CleanText :=
  let body := stripTrailingNoise t
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then
    concatCleanLinear [ct "\"", body, ct "\""]
  else
    let clean := stripTrailingDotClean body
    concatCleanLinear [ct "\"", clean, ct ",\""]

/-- MLA 9th §2.90: lowercase articles, coordinating conjunctions, and ALL prepositions regardless of length. -/
def mlaMinorWords : List (List Char) :=
  ["a", "an", "the",
   "and", "but", "for", "nor", "or", "so", "yet",
   "about", "above", "across", "after", "against", "along", "amid", "amidst",
   "among", "amongst", "around", "as", "at", "atop", "before", "behind", "below",
   "beneath", "beside", "besides", "between", "beyond", "by", "circa", "concerning",
   "despite", "down", "during", "except", "from", "in", "inside", "into", "like",
   "near", "of", "off", "on", "onto", "out", "outside", "over", "past", "per",
   "regarding", "round", "since", "through", "throughout", "till", "to", "toward",
   "towards", "under", "underneath", "unlike", "until", "unto", "up", "upon",
   "versus", "via", "with", "within", "without"].map String.toList

private def isSubtitleBreakChar (c : Char) : Bool :=
  c == ':' || c == '?' || c == '!' || c == '—'

private def isSubtitleBreakPunct (cs : List Char) : Bool :=
  match cs with
  | [c] => isSubtitleBreakChar c
  | _ => false

private def isWordSubtitleBreak (cs : List Char) : Bool :=
  match cs.reverse with
  | c :: _ => isSubtitleBreakChar c
  | [] => false

private def isWordToken : TitleToken → Bool
  | .punct _ => false
  | _ => true

private def hasMoreWordTokens : List TitleToken → Bool
  | [] => false
  | tok :: rest => isWordToken tok || hasMoreWordTokens rest

private def titleCaseMLAPart (forceCap : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  if forceCap || !mlaMinorWords.contains low.chars then Title.capitalizeClean w
  else low

private def titleCaseMLAWord (forceCap : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then titleCaseMLAPart forceCap w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | p :: rest =>
        titleCaseMLAPart (idx == 0) p :: go (idx + 1) rest
    intercalateCleanLinear (ct "-") (go 0 parts)

private def renderTokMLA (preserveCase forceCap : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w => if preserveCase then w else titleCaseMLAWord forceCap w
  | .properNoun w | .acronym w | .quotedSpan w | .punct w => w

def renderTitleCaseMLA (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else
    let normToks := wt.tokens.filterMap Title.normalizeToken
    let rec collect (capNext hasPrev prevOpen inDQuote inSQuote : Bool)
        (revAcc : List CleanText) : List TitleToken → List CleanText
      | [] => revAcc
      | tok :: rest =>
        let isLastWord := isWordToken tok && !hasMoreWordTokens rest
        let forceCap := capNext || isLastWord
        let piece := renderTokMLA preserveCase forceCap tok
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
          | .punct p => if isSubtitleBreakPunct p.chars then true else capNext
          | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
            isWordSubtitleBreak w.chars
        let nextOpen :=
          if isDQ then !inDQuote
          else if isSQ then !inSQuote
          else match tok with
            | .punct p => Title.isOpeningPunct p.chars
            | _ => false
        let nextInDQ := if isDQ then !inDQuote else inDQuote
        let nextInSQ := if isSQ then !inSQuote else inSQuote
        collect nextCap true nextOpen nextInDQ nextInSQ revAcc' rest
    let revPieces := collect true false false false false [] normToks
    Title.stripTrailingDanglingClean (concatCleanLinear revPieces.reverse)

private def containerCaseMLAPart (forceCap : Bool) (w : CleanText) : CleanText :=
  let low := Title.lowerClean w
  let letters := w.chars.filter isAsciiAlpha
  if isAllUpperWord w.chars then
    if !forceCap && mlaMinorWords.contains low.chars then low
    else if letters.length <= 5 then w
    else Title.capitalizeClean w
  else if hasInternalUpper w.chars then w
  else if !forceCap && mlaMinorWords.contains low.chars then low
  else capitalizeFirstAsciiClean w

private def containerCaseMLAWord (forceCap : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then containerCaseMLAPart forceCap w
  else
    let parts := splitOnCharClean '-' false w
    let rec go (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | p :: rest =>
        containerCaseMLAPart (idx == 0) p :: go (idx + 1) rest
    intercalateCleanLinear (ct "-") (go 0 parts)

def renderContainerTitleMLA (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripTrailingNoise (Title.trimCollapseClean c.text)
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (capNext : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let isLast := ws.isEmpty
        let nextCap := isWordSubtitleBreak w.chars
        containerCaseMLAWord (capNext || isLast) w :: mapWords nextCap ws
    intercalateCleanLinear (ct " ") (mapWords true words)

/-- MLA 9th §2.138 inclusive page number elision. -/
def elidePageRange (start finish : Nat) : CleanText :=
  if finish <= start then CleanText.ofNat start
  else
    let endTxt :=
      if start < 100 || start / 100 != finish / 100 || start % 100 == 0 then
        CleanText.ofNat finish
      else
        CleanText.ofNat (finish % 100)
    concatCleanLinear [CleanText.ofNat start, enDashClean, endTxt]

/-- MLA 9th Works Cited page / location formatter (`p. 42`, `pp. 123–25`). -/
def formatLocatorWorksCited : Locator → CleanText
  | .single p => concatCleanLinear [ct "p. ", CleanText.ofNat p]
  | .numericRange s f =>
    if f <= s then concatCleanLinear [ct "p. ", CleanText.ofNat s]
    else concatCleanLinear [ct "pp. ", elidePageRange s f]
  | .alphaRange s f => concatCleanLinear [ct "pp. ", s, enDashClean, f]
  | .roman v =>
    let vn := normalizeToEnDashes v
    if vn.chars.contains '–' then CleanText.append (ct "pp. ") vn
    else CleanText.append (ct "p. ") vn
  | .list ps =>
    let psNorm := ps.map normalizeToEnDashes
    let joined := intercalateCleanLinear (ct ", ") psNorm
    let isPlural := psNorm.length > 1 || psNorm.any (fun p => p.chars.contains '–')
    if isPlural then CleanText.append (ct "pp. ") joined
    else CleanText.append (ct "p. ") joined
  | .articleNumber num => CleanText.append (ct "article ") num
  | .para s none => CleanText.append (ct "para. ") (CleanText.ofNat s)
  | .para s (some f) =>
    if f <= s then CleanText.append (ct "para. ") (CleanText.ofNat s)
    else concatCleanLinear [ct "paras. ", elidePageRange s f]
  | .statute pin => pin
  | .timestamp ts => ts
  | .actSceneLine act scene line => concatCleanLinear [act, ct ".", scene, ct ".", line]
  | .custom text => text

/-- MLA 9th §5.93: preserve `https://doi.org/` prefix for DOIs. -/
def formatDoiMLA (u : NormalizedUrl) : CleanText :=
  match stripDoiPrefixChars u.raw.chars with
  | some rest =>
    match CleanText.ofChars? rest with
    | some suf => CleanText.append (ct "https://doi.org/") suf
    | none => u.raw
  | none => u.raw

/-- MLA 9th §5.96: strip `https://` and `http://` from plain URLs while preserving `https://doi.org/`. -/
def formatUrlMLA (u : NormalizedUrl) : CleanText :=
  if u.isDoi then formatDoiMLA u
  else
    match stripHttpSchemeChars u.raw.chars with
    | some rest =>
      match CleanText.ofChars? rest with
      | some stripped => stripped
      | none => u.raw
    | none => u.raw

def stripPrefixesCI (prefixes : List (List Char)) (t : CleanText) : Option CleanText :=
  let t1 := Title.trimCollapseClean t
  let low := t1.chars.map Title.asciiToLower
  let trimmed := match prefixes.find? (fun p => listHasPrefix low p) with
    | some p => (t1.chars.drop p.length).dropWhile isUnicodeWhitespace
    | none => t1.chars
  match CleanText.ofChars? trimmed with
  | some c =>
    let c' := stripTrailingDotsAndNoise (Title.trimCollapseClean c)
    if c'.isEmpty then none else some c'
  | none => none

def cleanVolumeNum? (v : CleanText) : Option CleanText :=
  stripPrefixesCI (["volumes ", "volume ", "vols.", "vols ", "vol.", "vol "].map String.toList) v

def cleanIssueNum? (i : CleanText) : Option CleanText :=
  stripPrefixesCI (["issue ", "iss.", "iss ", "no.", "no ", "#"].map String.toList) i

end CampCite.MLA9.FormatText
