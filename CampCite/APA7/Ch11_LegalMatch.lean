import CampCite.Core

namespace CampCite.APA7.Ch11_LegalMatch

open CampCite.Core

def isDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

def isAsciiLetter (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

def isWordChar (c : Char) : Bool :=
  isAsciiLetter c || isDigit c

def toLowerAsciiList (cs : List Char) : List Char :=
  cs.map Title.asciiToLower

def isOpenBracket (c : Char) : Bool :=
  c == '[' || c == '(' || c == '（' || c == '【'

def isCloseBracket (c : Char) : Bool :=
  c == ']' || c == ')' || c == '）' || c == '】'

private def isSpaceOrTab (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n'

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

private def isLeftBounded (patFirst : Char) (prev : Option Char) : Bool :=
  if !isWordChar patFirst then true
  else match prev with
    | none => true
    | some p => !isWordChar p && p != '.'

private def isRightBounded (patLast : Char) (next : Option Char) : Bool :=
  if !isWordChar patLast then true
  else match next with
    | none => true
    | some n => !isWordChar n

private def kmpSearchBoundedAux (hayArr pat : Array Char) (lps : Array Nat) (n m : Nat)
    (patFirst patLast : Char) : Nat → Nat → List Char → Nat → Bool
  | 0, _, _, _ => false
  | _, _, [], _ => false
  | fuel + 1, i, c :: cs, j =>
    if c == pat.getD j '\x00' then
      if j + 1 >= m then
        let start := i + 1 - m
        let prev := if start == 0 then none else some (hayArr.getD (start - 1) '\x00')
        let next := if i + 1 >= n then none else some (hayArr.getD (i + 1) '\x00')
        if isLeftBounded patFirst prev && isRightBounded patLast next then true
        else
          kmpSearchBoundedAux hayArr pat lps n m patFirst patLast
            fuel (i + 1) cs (lps.getD (m - 1) 0)
      else
        kmpSearchBoundedAux hayArr pat lps n m patFirst patLast fuel (i + 1) cs (j + 1)
    else if j > 0 then
      kmpSearchBoundedAux hayArr pat lps n m patFirst patLast fuel i (c :: cs) (lps.getD (j - 1) 0)
    else
      kmpSearchBoundedAux hayArr pat lps n m patFirst patLast fuel (i + 1) cs 0

/-- Total O(|hay| + |needle|) KMP search anchored at word/dot boundaries on word-char ends. -/
def containsWordBounded (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | [p0] =>
    let hayArr := hay.toArray
    let n := hayArr.size
    let rec scan : Nat → List Char → Bool
      | _, [] => false
      | i, c :: cs =>
        if c == p0 then
          let prev := if i == 0 then none else some (hayArr.getD (i - 1) '\x00')
          let next := if i + 1 >= n then none else some (hayArr.getD (i + 1) '\x00')
          if isLeftBounded p0 prev && isRightBounded p0 next then true
          else scan (i + 1) cs
        else scan (i + 1) cs
    scan 0 hay
  | p0 :: _ =>
    let hayArr := hay.toArray
    let pat := needle.toArray
    let m := pat.size
    let n := hayArr.size
    if m > n then false
    else
      let patLast := pat.getD (m - 1) '\x00'
      let lps := kmpBuildLpsAux pat m (2 * m) 1 0 (Array.replicate m 0)
      kmpSearchBoundedAux hayArr pat lps n m p0 patLast (2 * n + 1) 0 hay 0

private def isCalendarYear (a b c d : Char) : Bool :=
  isDigit a && isDigit b && isDigit c && isDigit d &&
  ((a == '1' && '5' <= b && b <= '9') || (a == '2' && b == '0'))

private def rejectedYearMarkers : List (List Char) :=
  ["s.", "sec.", "sect.", "section", "p.", "pp.", "para.", "paras.",
   "no.", "no", "art.", "article", "cl.", "ch.", "c.", "cap.",
   "pt.", "reg.", "sched.", "vol."].map (fun s => s.toList.reverse)

private def isPrecededByMarker (revPrefix : List Char) : Bool :=
  let trimmed := (toLowerAsciiList revPrefix).dropWhile isSpaceOrTab
  let directSym := match trimmed with
    | '§' :: _ | '#' :: _ | '№' :: _ | '/' :: _ => true
    | _ => false
  let dashAfterLetter := match revPrefix with
    | '-' :: p :: _ | '–' :: p :: _ => isAsciiLetter p
    | _ => false
  let markerHit := rejectedYearMarkers.any (fun revM =>
    listHasPrefix trimmed revM &&
    match trimmed.drop revM.length with
    | [] => true
    | prev :: _ => !isWordChar prev && prev != '.')
  directSym || dashAfterLetter || markerHit

private def isClauseStop (c : Char) : Bool :=
  c == ',' || c == ';' || c == ':' || c == '\n' || isOpenBracket c || isCloseBracket c

private def isReporterToken (cs : List Char) : Bool :=
  let hasLetter := cs.any isAsciiLetter
  let hasDot := cs.contains '.'
  let hasDigitNoDash := cs.any isDigit && !cs.contains '-'
  let isShortAllCaps :=
    cs.length >= 1 && cs.length <= 6 && cs.all (fun c => 'A' <= c && c <= 'Z')
  hasLetter && (hasDot || hasDigitNoDash || isShortAllCaps)

private def splitWordsSimple (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
    | c :: rest =>
      if c == ' ' || c == '\t' then
        go [] (if cur.isEmpty then acc else cur.reverse :: acc) rest
      else go (c :: cur) acc rest
  go [] [] cs

private def connectorWords : List (List Char) :=
  ["of", "in", "on", "at", "by", "for", "from", "to",
   "and", "or", "amended", "enacted"].map String.toList

private def isAfterVolumeReporter (revPrefix : List Char) : Bool :=
  let clause := (revPrefix.takeWhile (fun c => !isClauseStop c)).reverse
  match (splitWordsSimple clause).reverse with
  | lastTok :: revEarlier =>
    let hasVolNum := revEarlier.any (fun t => !t.isEmpty && t.all isDigit)
    let afterLastVol := (revEarlier.takeWhile (fun t => !(t.all isDigit))).reverse
    let hasConnector := afterLastVol.any (fun t => connectorWords.contains (toLowerAsciiList t))
    hasVolNum && !hasConnector && isReporterToken lastTok
  | [] => false

private def isYearTrailingOk : List Char → Bool
  | [] => true
  | c :: cs =>
    if isDigit c || isAsciiLetter c then false
    else if c == '.' then
      match cs with | d :: _ => !isDigit d | [] => true
    else true

private def isPrecededByOf (revPrefix : List Char) : Bool :=
  match (toLowerAsciiList revPrefix).dropWhile isSpaceOrTab with
  | 'f' :: 'o' :: [] => true
  | 'f' :: 'o' :: c :: _ => !isWordChar c && c != '.'
  | _ => false

private def isInsideBrackets (revPrefix rest : List Char) : Bool :=
  let openLeft :=
    match revPrefix.dropWhile (fun c => !isOpenBracket c && !isCloseBracket c) with
    | c :: _ => isOpenBracket c
    | [] => false
  let closeRight :=
    match rest.dropWhile (fun c => !isOpenBracket c && !isCloseBracket c) with
    | c :: _ => isCloseBracket c
    | [] => false
  openLeft && closeRight

private def isEcliYear (revPrefix rest : List Char) : Bool :=
  match revPrefix, rest with
  | ':' :: _, ':' :: _ => true
  | _, _ => false

/-- Extract calendar year (1500–2099), ignoring section/page/reporter numbers and preferring `of`/bracket/ECLI years. -/
def extractEmbeddedYearChars (cs : List Char) : Option (List Char) :=
  let rec go (revPrefix : List Char) (lastLow : Option (List Char)) :
      List Char → Option (List Char)
    | a :: b :: c :: d :: rest =>
      let prevDigit := match revPrefix with | p :: _ => isDigit p | [] => false
      if !prevDigit && isCalendarYear a b c d && isYearTrailingOk rest &&
         !isPrecededByMarker revPrefix && !isAfterVolumeReporter revPrefix then
        let yr := [a, b, c, d]
        if isPrecededByOf revPrefix || isInsideBrackets revPrefix rest ||
           isEcliYear revPrefix rest then
          some yr
        else
          go (a :: revPrefix) (some yr) (b :: c :: d :: rest)
      else
        go (a :: revPrefix) lastLow (b :: c :: d :: rest)
    | _ => lastLow
  go [] none cs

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

private def startsWithStandaloneYear (cit yr : List Char) : Bool :=
  let trimmed := cit.dropWhile (fun c => c == ' ' || c == '\t')
  if listHasPrefix trimmed yr then
    match trimmed.drop yr.length with
    | '/' :: _ => true
    | ' ' :: rest | '\t' :: rest =>
      match rest.dropWhile (fun c => c == ' ' || c == '\t') with
      | x :: _ => isAsciiLetter x || isOpenBracket x
      | [] => false
    | _ => false
  else false

/-- True when `cit` encodes the decision year in brackets, ECLI `:YYYY:`, leading `YYYY <court/(>`, or standalone `YYYY (`. -/
def legalCitationContainsYear (cit yr : List Char) : Bool :=
  if yr.isEmpty || cit.isEmpty then false
  else
    let rec scan (revPrefix : List Char) : List Char → Bool
      | [] => false
      | c :: cs =>
        if isOpenBracket c then
          let afterOpen := cs.dropWhile (fun x => x == ' ')
          if listHasPrefix afterOpen yr then
            let afterYr := (afterOpen.drop yr.length).dropWhile (fun x => x == ' ')
            match afterYr with
            | close :: _ => if isCloseBracket close then true else scan (c :: revPrefix) cs
            | [] => scan (c :: revPrefix) cs
          else scan (c :: revPrefix) cs
        else if c == ':' then
          if listHasPrefix cs yr then
            match cs.drop yr.length with
            | ':' :: _ => true
            | _ => scan (c :: revPrefix) cs
          else scan (c :: revPrefix) cs
        else
          let prevWord := match revPrefix with | p :: _ => isWordChar p | [] => false
          if !prevWord && listHasPrefix (c :: cs) yr then
            let afterSp := ((c :: cs).drop yr.length).dropWhile (fun x => x == ' ' || x == '\t')
            match afterSp with
            | x :: _ =>
              if isOpenBracket x && !isPrecededByMarker revPrefix &&
                 !isAfterVolumeReporter revPrefix then true
              else scan (c :: revPrefix) cs
            | [] => scan (c :: revPrefix) cs
          else scan (c :: revPrefix) cs
    startsWithStandaloneYear cit yr || scan [] cit

def isUsCodeCitation (cit : List Char) : Bool :=
  let low := toLowerAsciiList cit
  ["u.s.c.", "stat.", "c.f.r.", "pub. l."].any (fun tok => containsWordBounded low tok.toList)

private def unreportedPrefixes : List (List Char) :=
  ["no.", "no ", "case no.", "docket no.", "docket ",
   "civil action no.", "civ. no.", "crim. no.", "cr. no.", "file no."].map String.toList

def isUnreportedCaseCitation (cit : List Char) : Bool :=
  let trimmed := (toLowerAsciiList cit).dropWhile isSpaceOrTab
  trimmed.isEmpty ||
  unreportedPrefixes.any (fun p => listHasPrefix trimmed p) ||
  containsWordBounded trimmed "wl".toList ||
  containsWordBounded trimmed "lexis".toList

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
   "hca", "fca", "nswca", "nswsc", "vsca", "vsc", "scc",
   "ecli:eu:c", "ecli:eu:t", "ecli:eu:f",
   "case c-", "case t-", "case f-"].map String.toList

def courtIsEncoded (court cit : List Char) : Bool :=
  if court.isEmpty then true
  else if cit.isEmpty then false
  else
    let lowCit := toLowerAsciiList cit
    let lowCourt := toLowerAsciiList court
    containsWordBounded lowCit lowCourt || hasUsReports cit ||
    courtEncodedTokens.any (fun tok => containsWordBounded lowCit tok)

private def hasCjkChar (cs : List Char) : Bool :=
  cs.any (fun c => 0x4E00 <= c.toNat && c.toNat <= 0x9FFF)

private def canonicalJurisdiction (jur : List Char) : List Char :=
  let low := toLowerAsciiList jur
  if ["uk", "u.k.", "united kingdom", "england and wales", "great britain"].any
       (fun s => low == s.toList) then "UK".toList
  else if ["hk", "h.k.", "hong kong", "hong kong sar", "hksar"].any
       (fun s => low == s.toList) then "HK".toList
  else if ["cn", "china", "prc", "people's republic of china"].any
       (fun s => low == s.toList) then "CN".toList
  else if ["au", "australia", "commonwealth of australia"].any
       (fun s => low == s.toList) then "AU".toList
  else if ["us", "u.s.", "usa", "u.s.a.", "united states", "united states of america"].any
       (fun s => low == s.toList) then "US".toList
  else if ["ca", "canada"].any (fun s => low == s.toList) then "CA".toList
  else if ["eu", "european union"].any (fun s => low == s.toList) then "EU".toList
  else jur.map Title.asciiToUpper

private def jurisdictionTokens : List Char → List (List Char)
  | ['U', 'K'] => ["c. ", "ukpga", "uksi", "united kingdom", "(uk)"].map String.toList
  | ['H', 'K'] => ["cap.", "ordinance", "hong kong", "(hk)"].map String.toList
  | ['C', 'N'] => ["people's republic of china", "china", "prc", "order no."].map String.toList
  | ['A', 'U'] => ["(cth)", "australia", "(nsw)", "(vic)", "(qld)"].map String.toList
  | ['U', 'S'] => ["u.s.c.", "stat.", "pub. l.", "united states", "u.s."].map String.toList
  | ['C', 'A'] => ["r.s.c.", "s.c.", "canada", "(ca)"].map String.toList
  | ['E', 'U'] => ["(eu)", "(ec)", "(eec)", "european union", "oj "].map String.toList
  | _ => []

def jurisdictionIsObvious (jur combined : List Char) : Bool :=
  if jur.isEmpty then true
  else
    let lowComb := toLowerAsciiList combined
    let lowJur := toLowerAsciiList jur
    let canon := canonicalJurisdiction jur
    containsWordBounded lowComb lowJur ||
    (canon == ['C', 'N'] && hasCjkChar combined) ||
    (jurisdictionTokens canon).any (fun tok => containsWordBounded lowComb tok)

private def trailingAbbrevWords : List (List Char) :=
  ["corp", "inc", "co", "ltd", "llc", "llp", "plc", "bros", "assn", "no", "nos",
   "dept", "dist", "govt", "intl", "natl", "univ", "seq", "jr", "sr", "pty", "st",
   "u.s", "u.k", "p.c", "n.a", "s.a", "b.v", "a.g", "g.m.b.h"].map (fun s => s.toList.reverse)

/-- Strip a trailing sentence period while preserving known legal/corporate abbreviation dots. -/
def stripNonAbbrevTrailingDot (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | '.' :: rest =>
    let lowRest := toLowerAsciiList rest
    let isAbbrev := trailingAbbrevWords.any (fun revAbb =>
      listHasPrefix lowRest revAbb &&
      match lowRest.drop revAbb.length with
      | [] => true
      | prev :: _ => !isWordChar prev && prev != '.')
    if isAbbrev then t
    else
      ⟨rest.reverse, by
        have h1 : isCleanChars t.chars.reverse = true := by
          simpa [isCleanChars, List.all_reverse] using t.clean
        rw [hRev] at h1
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h1
        simpa [isCleanChars, List.all_reverse] using h1.2⟩
  | _ => t

end CampCite.APA7.Ch11_LegalMatch
