import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch11_Legal

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

private def isDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def isAsciiLetter (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def toLowerAsciiList (cs : List Char) : List Char :=
  cs.map Title.asciiToLower

private def kmpBuildLpsAux (pat : Array Char) (m : Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, lps => lps
  | fuel + 1, i, len, lps =>
    if i >= m then lps
    else if pat.getD i '\x00' == pat.getD len '\x00' then
      let len' := len + 1
      kmpBuildLpsAux pat m fuel (i + 1) len' (lps.setIfInBounds i len')
    else if len > 0 then
      kmpBuildLpsAux pat m fuel i (lps.getD (len - 1) 0) lps
    else
      kmpBuildLpsAux pat m fuel (i + 1) 0 lps

private def kmpSearchList (pat : Array Char) (lps : Array Nat) (m : Nat) :
    Nat → List Char → Nat → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | fuel + 1, c :: cs, j =>
    if c == pat.getD j '\x00' then
      if j + 1 >= m then true
      else kmpSearchList pat lps m fuel cs (j + 1)
    else if j > 0 then
      kmpSearchList pat lps m fuel (c :: cs) (lps.getD (j - 1) 0)
    else
      kmpSearchList pat lps m fuel cs 0

/-- Total O(|hay| + |needle|) KMP substring search using bounded total array indexing. -/
private def containsSublist (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | [p0] => hay.contains p0
  | _ =>
    let pat := needle.toArray
    let m := pat.size
    let n := hay.length
    if m > n then false
    else
      let lps := kmpBuildLpsAux pat m (2 * m) 1 0 (Array.replicate m 0)
      kmpSearchList pat lps m (2 * n + 1) hay 0

private def isCalendarYear (a b c d : Char) : Bool :=
  isDigit a && isDigit b && isDigit c && isDigit d &&
  ((a == '1' && '5' <= b && b <= '9') || (a == '2' && b == '0'))

/-- Extract the first 4-digit calendar year (1500–2099) bounded by non-digits. -/
def extractEmbeddedYearChars (cs : List Char) : Option (List Char) :=
  let rec go (prevDigit : Bool) : List Char → Option (List Char)
    | a :: b :: c :: d :: rest =>
      let nextDigit := match rest with | x :: _ => isDigit x | [] => false
      if !prevDigit && !nextDigit && isCalendarYear a b c d then
        some [a, b, c, d]
      else
        go (isDigit a) (b :: c :: d :: rest)
    | _ => none
  go false cs

def extractEmbeddedYear (t : CleanText) : Option CleanText :=
  match extractEmbeddedYearChars t.chars with
  | none => none
  | some ys => CleanText.ofChars? ys

def extractEmbeddedYearNat (cs : List Char) : Option Nat :=
  match extractEmbeddedYearChars cs with
  | some [a, b, c, d] =>
    some ((a.toNat - '0'.toNat) * 1000 + (b.toNat - '0'.toNat) * 100 +
          (c.toNat - '0'.toNat) * 10 + (d.toNat - '0'.toNat))
  | _ => none

def textContainsYear (hay yr : List Char) : Bool :=
  if yr.isEmpty then false
  else
    let rec go (prevDigit : Bool) : List Char → Bool
      | [] => false
      | c :: cs =>
        if !prevDigit && listHasPrefix (c :: cs) yr then
          let after := (c :: cs).drop yr.length
          let nextDigit := match after with | x :: _ => isDigit x | [] => false
          if !nextDigit then true else go (isDigit c) cs
        else
          go (isDigit c) cs
    go false hay

private def isOpenBracket (c : Char) : Bool :=
  c == '[' || c == '(' || c == '（' || c == '【'

private def isCloseBracket (c : Char) : Bool :=
  c == ']' || c == ')' || c == '）' || c == '】'

/-- True when `cit` encodes the decision year in brackets, ECLI `:YYYY:`, or leading `YYYY <court>`. -/
def legalCitationContainsYear (cit yr : List Char) : Bool :=
  if yr.isEmpty || cit.isEmpty then false
  else
    let startsWithYrLetter :=
      if listHasPrefix cit yr then
        let after := (cit.drop yr.length).dropWhile (fun c => c == ' ')
        match after with | x :: _ => isAsciiLetter x | [] => false
      else false
    let rec scan : List Char → Bool
      | [] => false
      | c :: cs =>
        if isOpenBracket c then
          let afterOpen := cs.dropWhile (fun x => x == ' ')
          if listHasPrefix afterOpen yr then
            let afterYr := (afterOpen.drop yr.length).dropWhile (fun x => x == ' ')
            match afterYr with
            | close :: _ => if isCloseBracket close then true else scan cs
            | [] => scan cs
          else scan cs
        else if c == ':' then
          if listHasPrefix cs yr then
            match cs.drop yr.length with
            | ':' :: _ => true
            | _ => scan cs
          else scan cs
        else scan cs
    startsWithYrLetter || scan cit

private def isUsCodeCitation (cit : List Char) : Bool :=
  let low := toLowerAsciiList cit
  containsSublist low "u.s.c.".toList || containsSublist low "stat.".toList ||
  containsSublist low "c.f.r.".toList || containsSublist low "pub. l.".toList

private def hasUsReports (cit : List Char) : Bool :=
  let rec go (sawDigit : Bool) : List Char → Bool
    | [] => false
    | ' ' :: 'U' :: '.' :: 'S' :: '.' :: ' ' :: d :: rest =>
      if sawDigit && isDigit d then true else go false ('U' :: '.' :: 'S' :: '.' :: ' ' :: d :: rest)
    | c :: rest => go (isDigit c) rest
  go false cit

private def courtEncodedTokens : List (List Char) :=
  ["uksc", "ukhl", "ewca", "ewhc", "ukut", "ukpc",
   "hkcfa", "hkcfar", "hkca", "hkcfi", "hkdc",
   "hca", "fca", "nswca", "nswsc", "vsca", "vsc",
   "ecli:eu:c", "ecli:eu:t", "case c-", "case t-"].map String.toList

private def courtIsEncoded (court cit : List Char) : Bool :=
  if court.isEmpty then true
  else if cit.isEmpty then false
  else
    let lowCit := toLowerAsciiList cit
    let lowCourt := toLowerAsciiList court
    containsSublist lowCit lowCourt || hasUsReports cit ||
    courtEncodedTokens.any (fun tok => containsSublist lowCit tok)

private def hasCjkChar (cs : List Char) : Bool :=
  cs.any (fun c => 0x4E00 <= c.toNat && c.toNat <= 0x9FFF)

private def jurisdictionTokens : List Char → List (List Char)
  | ['U', 'K'] => ["c. ", "ukpga", "uksi", "united kingdom", "(uk)"].map String.toList
  | ['H', 'K'] => ["cap.", "ordinance", "hong kong", "(hk)"].map String.toList
  | ['C', 'N'] => ["people's republic of china", "china", "prc", "order no."].map String.toList
  | ['A', 'U'] => ["(cth)", "australia", "(nsw)", "(vic)", "(qld)"].map String.toList
  | ['U', 'S'] => ["u.s.c.", "stat.", "pub. l.", "united states", "u.s."].map String.toList
  | ['E', 'U'] => ["(eu)", "(ec)", "(eec)", "european union", "oj "].map String.toList
  | _ => []

private def jurisdictionIsObvious (jur combined : List Char) : Bool :=
  if jur.isEmpty then true
  else
    let lowComb := toLowerAsciiList combined
    let lowJur := toLowerAsciiList jur
    let upJur := jur.map Title.asciiToUpper
    containsSublist lowComb lowJur ||
    (upJur == ['C', 'N'] && hasCjkChar combined) ||
    (jurisdictionTokens upJur).any (fun tok => containsSublist lowComb tok)

def legalTitleVerbatim (r : APARecord) : CleanText :=
  stripTrailingDotClean (renderTitleSentence true r.title)

def legalInTextLabel (r : APARecord) : CleanText :=
  let fromShort := match r.shortTitle with
    | some st => stripTrailingDotClean (renderTitleSentence true st)
    | none => CleanText.empty
  if !fromShort.isEmpty then fromShort
  else
    let fromTitle := legalTitleVerbatim r
    if !fromTitle.isEmpty then fromTitle
    else match r.legalCitation with
      | some lc => stripTrailingDotClean lc
      | none => ct "Untitled"

def legalSortYear (r : APARecord) : Option Nat :=
  match r.legalCitation.bind (fun lc => extractEmbeddedYearNat lc.chars) with
  | some y => some y
  | none => extractEmbeddedYearNat (legalTitleVerbatim r).chars

/-- APA Ch. 11 in-text date: omits embedded year in legislation title and `n.d.` on consolidated statutes. -/
def legalInTextDate (r : APARecord) (suffix : Option Char) : Option CleanText :=
  let label := legalInTextLabel r
  let rawYr : Option CleanText :=
    match r.date with
    | .noDate =>
      let emb := match r.legalCitation.bind extractEmbeddedYear with
        | some y => some y
        | none => extractEmbeddedYear (legalTitleVerbatim r)
      match emb with
      | some y => some (FormatDates.attachSuffix y false suffix)
      | none =>
        if r.legalCitation.isSome then
          if suffix.isSome then some (FormatDates.dateWithSuffix .noDate suffix) else none
        else some (FormatDates.dateWithSuffix .noDate suffix)
    | ds => some (FormatDates.dateWithSuffix ds suffix)
  match rawYr with
  | none => none
  | some yr =>
    if r.apaSection == .ch11_5_legislation && suffix.isNone && textContainsYear label.chars yr.chars then
      none
    else some yr

private def assembleLegalReference (title cit sep : CleanText)
    (parenParts : List CleanText) (r : APARecord) : List APASegment :=
  let trans := translatedTitleText r
  let headBase :=
    if !title.isEmpty then
      let titleWithTrans := CleanText.append title trans
      if cit.isEmpty then titleWithTrans
      else CleanText.concat [titleWithTrans, sep, cit]
    else cit
  let filteredParen := parenParts.filter (fun t => !t.isEmpty)
  let withParen :=
    if filteredParen.isEmpty then headBase
    else CleanText.concat [headBase, ct " (", CleanText.intercalate (ct " ") filteredParen, ct ")"]
  let body := if withParen.isEmpty then [] else [.plain (appendPeriodSafe withParen)]
  body ++ availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb

/-- APA §11.4 case law: roman reference with US Bluebook + UK/HK/CN/AU/EU adaptations. -/
def formatCase (r : APARecord) (suffix : Option Char) : List APASegment :=
  let caseName := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      let emb := match extractEmbeddedYear cit with
        | some y => some y
        | none => extractEmbeddedYear caseName
      match emb with
      | some y => if suffix.isSome then FormatDates.attachSuffix y false suffix else CleanText.empty
      | none =>
        if cit.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let finalYr :=
    if !rawYr.isEmpty && suffix.isNone &&
       (match extractEmbeddedYearChars rawYr.chars with
        | some yrCs => legalCitationContainsYear cit.chars yrCs
        | none => false) then
      CleanText.empty
    else rawYr
  let courtTxt := match r.court with
    | some c => if courtIsEncoded c.chars cit.chars then CleanText.empty else c
    | none => CleanText.empty
  assembleLegalReference caseName cit (ct ", ") [courtTxt, finalYr] r

/-- APA §11.5 legislation: roman reference with US Bluebook + UK/HK/CN/AU/EU adaptations. -/
def formatLegislation (r : APARecord) (suffix : Option Char) : List APASegment :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let sep := match cit.chars.head? with
    | some '(' | some '[' | some '（' => ct " "
    | _ => ct ", "
  let combined := CleanText.concat [title, ct " ", cit]
  let isUsCode := isUsCodeCitation cit.chars
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      let emb := match extractEmbeddedYear title with
        | some y => some y
        | none => extractEmbeddedYear cit
      match emb with
      | some y =>
        if suffix.isSome || isUsCode then FormatDates.attachSuffix y false suffix
        else CleanText.empty
      | none =>
        if cit.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let finalYr :=
    if !rawYr.isEmpty && suffix.isNone && !isUsCode && textContainsYear combined.chars rawYr.chars then
      CleanText.empty
    else rawYr
  let jurTxt := match r.jurisdiction with
    | some j => if jurisdictionIsObvious j.chars combined.chars then CleanText.empty else j
    | none => CleanText.empty
  assembleLegalReference title cit sep [jurTxt, finalYr] r

def diagnoseCase (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_CASE_NAME" "Case law requires a case name or legal citation." r.id]
  else []

def diagnoseLegislation (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_LEGISLATION_TITLE" "Legislation requires a title or legal citation." r.id]
  else []

end CampCite.APA7.Ch11_Legal
