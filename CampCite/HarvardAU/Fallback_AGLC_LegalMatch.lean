import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_AGLC_LegalMatch

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def isWordChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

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

private def kmpSearchAux (bounded : Bool) (hayArr pat : Array Char) (lps : Array Nat) (n m : Nat)
    (patFirst patLast : Char) : Nat → Nat → List Char → Nat → Bool
  | 0, _, _, _ => false
  | _, _, [], _ => false
  | fuel + 1, i, c :: cs, j =>
    if c == pat.getD j '\x00' then
      if j + 1 >= m then
        let start := i + 1 - m
        let ok :=
          if !bounded then true
          else
            let prev := if start == 0 then none else some (hayArr.getD (start - 1) '\x00')
            let next := if i + 1 >= n then none else some (hayArr.getD (i + 1) '\x00')
            isLeftBounded patFirst prev && isRightBounded patLast next
        if ok then true
        else
          kmpSearchAux bounded hayArr pat lps n m patFirst patLast
            fuel (i + 1) cs (lps.getD (m - 1) 0)
      else
        kmpSearchAux bounded hayArr pat lps n m patFirst patLast fuel (i + 1) cs (j + 1)
    else if j > 0 then
      kmpSearchAux bounded hayArr pat lps n m patFirst patLast fuel i (c :: cs) (lps.getD (j - 1) 0)
    else
      kmpSearchAux bounded hayArr pat lps n m patFirst patLast fuel (i + 1) cs 0

def kmpContains (bounded : Bool) (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | [p0] =>
    if !bounded then hay.contains p0
    else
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
      kmpSearchAux bounded hayArr pat lps n m p0 patLast (2 * n + 1) 0 hay 0

def containsWordBounded (hay needle : List Char) : Bool :=
  kmpContains true hay needle

def containsSubstr (hay needle : List Char) : Bool :=
  kmpContains false hay needle

private def isCalendarYear (a b c d : Char) : Bool :=
  isAsciiDigit a && isAsciiDigit b && isAsciiDigit c && isAsciiDigit d &&
  ((a == '1' && '5' <= b && b <= '9') || (a == '2' && b == '0'))

private def rejectedYearMarkers : List (List Char) :=
  ["s.", "s", "ss.", "ss", "sec.", "sec", "sect.", "sect", "section",
   "p.", "p", "pp.", "pp", "para.", "para", "paras.", "paras",
   "no.", "no", "art.", "art", "article", "cl.", "cl", "ch.", "ch",
   "c.", "cap.", "cap", "pt.", "pt", "reg.", "reg", "sch.", "sch",
   "sched.", "vol.", "vol"].map (fun s => s.toList.reverse)

private def isPrecededByMarker (revPrefix : List Char) : Bool :=
  let trimmed := toLowerAsciiList ((revPrefix.dropWhile isSpaceOrTab).take 16)
  let directSym := match trimmed with
    | '§' :: _ | '#' :: _ | '№' :: _ | '/' :: _ => true
    | _ => false
  let dashAfterWord := match revPrefix with
    | '-' :: p :: _ | '–' :: p :: _ => isWordChar p
    | _ => false
  let markerHit := rejectedYearMarkers.any (fun revM =>
    listHasPrefix trimmed revM &&
    match trimmed.drop revM.length with
    | [] => true
    | prev :: _ => !isWordChar prev && prev != '.')
  directSym || dashAfterWord || markerHit

private def isClauseStop (c : Char) : Bool :=
  c == ',' || c == ';' || c == ':' || c == '\n' || isOpenBracket c || isCloseBracket c

private def isReporterToken (cs : List Char) : Bool :=
  let hasLetter := cs.any isAsciiAlpha
  let hasDot := cs.contains '.'
  let hasDigitNoDash := cs.any isAsciiDigit && !cs.contains '-'
  let isShortAllCaps :=
    cs.length >= 1 && cs.length <= 6 && cs.all isAsciiUpper
  let isShortTitleReporter :=
    cs.length >= 2 && cs.length <= 4 &&
    match cs with
    | c :: rest => isAsciiUpper c && rest.all isAsciiLower
    | [] => false
  hasLetter && (hasDot || hasDigitNoDash || isShortAllCaps || isShortTitleReporter)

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
  let clause := ((revPrefix.take 64).takeWhile (fun c => !isClauseStop c)).reverse
  match (splitWordsSimple clause).reverse with
  | lastTok :: revEarlier =>
    let hasVolNum := revEarlier.any (fun t => !t.isEmpty && t.all isAsciiDigit)
    let afterLastVol := (revEarlier.takeWhile (fun t => !(t.all isAsciiDigit))).reverse
    let hasConnector := afterLastVol.any (fun t => connectorWords.contains (toLowerAsciiList t))
    hasVolNum && !hasConnector && isReporterToken lastTok
  | [] => false

private def isYearTrailingOk : List Char → Bool
  | [] => true
  | c :: cs =>
    if isAsciiDigit c || isAsciiAlpha c then false
    else if c == '.' then
      match cs with | d :: _ => !isAsciiDigit d | [] => true
    else true

private def isPrecededByOf (revPrefix : List Char) : Bool :=
  match toLowerAsciiList ((revPrefix.dropWhile isSpaceOrTab).take 16) with
  | 'f' :: 'o' :: [] => true
  | 'f' :: 'o' :: c :: _ => !isWordChar c && c != '.'
  | _ => false

private def isInsideBrackets (revPrefix rest : List Char) : Bool :=
  let openLeft :=
    match (revPrefix.take 64).dropWhile (fun c => !isOpenBracket c && !isCloseBracket c && c != '\n') with
    | c :: _ => isOpenBracket c
    | [] => false
  let closeRight :=
    match (rest.take 64).dropWhile (fun c => !isOpenBracket c && !isCloseBracket c && c != '\n') with
    | c :: _ => isCloseBracket c
    | [] => false
  openLeft && closeRight

private def isEcliYear (revPrefix rest : List Char) : Bool :=
  match revPrefix, rest with
  | ':' :: _, ':' :: _ => true
  | _, _ => false

def extractEmbeddedYearChars (cs : List Char) : Option (List Char) :=
  let rec go (revPrefix : List Char) (lastLow : Option (List Char)) :
      List Char → Option (List Char)
    | a :: b :: c :: d :: rest =>
      let prevDigit := match revPrefix with | p :: _ => isAsciiDigit p | [] => false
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

def textContainsYear (hay yrText : List Char) : Bool :=
  match extractEmbeddedYearChars yrText with
  | none => false
  | some yr =>
    let rec go (prevDigit : Bool) : List Char → Bool
      | [] => false
      | c :: cs =>
        if !prevDigit && listHasPrefix (c :: cs) yr then
          let after := (c :: cs).drop yr.length
          let nextDigit := match after with | x :: _ => isAsciiDigit x | [] => false
          if !nextDigit then true else go (isAsciiDigit c) cs
        else
          go (isAsciiDigit c) cs
    go false hay

private def startsWithStandaloneYear (cit yr : List Char) : Bool :=
  let trimmed := cit.dropWhile (fun c => c == ' ' || c == '\t')
  if listHasPrefix trimmed yr then
    match trimmed.drop yr.length with
    | ',' :: rest | ' ' :: rest | '\t' :: rest =>
      match rest.dropWhile (fun c => c == ' ' || c == '\t') with
      | x :: _ => isAsciiAlpha x || isAsciiDigit x
      | [] => false
    | _ => false
  else false

private def matchingClose (openCh : Char) : Char :=
  match openCh with
  | '(' => ')'
  | '[' => ']'
  | '（' => '）'
  | '【' => '】'
  | _ => ')'

private def isStandaloneYearAt (revPrefix cs yr : List Char) : Bool :=
  let prevWord := match revPrefix with | p :: _ => isWordChar p | [] => false
  if prevWord || !listHasPrefix cs yr then false
  else
    let after := cs.drop yr.length
    isYearTrailingOk after && !isPrecededByMarker revPrefix

private def balancedParenContainsYear (cit yr : List Char) : Bool :=
  let rec go (revPrefix : List Char) (stack : List (Char × Bool)) : List Char → Bool
    | [] => false
    | c :: cs =>
      if isOpenBracket c then
        go (c :: revPrefix) ((matchingClose c, false) :: stack) cs
      else if isCloseBracket c then
        match stack with
        | (exp, hit) :: rest =>
          if exp == c then
            if hit then true else go (c :: revPrefix) rest cs
          else go (c :: revPrefix) [] cs
        | [] => go (c :: revPrefix) [] cs
      else if !stack.isEmpty && isStandaloneYearAt revPrefix (c :: cs) yr then
        let stack' := match stack with
          | (exp, _) :: rest => (exp, true) :: rest
          | [] => []
        go (c :: revPrefix) stack' cs
      else
        go (c :: revPrefix) stack cs
  go [] [] cit

private def hasEcliYear (cit yr : List Char) : Bool :=
  let rec scan : List Char → Bool
    | [] => false
    | ':' :: cs =>
      if listHasPrefix cs yr then
        match cs.drop yr.length with
        | ':' :: _ => true
        | _ => scan cs
      else scan cs
    | _ :: cs => scan cs
  scan cit

def legalCitationContainsYear (cit yrText : List Char) : Bool :=
  match extractEmbeddedYearChars yrText with
  | none => false
  | some yr =>
    if cit.isEmpty then false
    else startsWithStandaloneYear cit yr || balancedParenContainsYear cit yr || hasEcliYear cit yr

def isUsCodeCitation (cit : List Char) : Bool :=
  let low := toLowerAsciiList cit
  ["u.s.c.", "stat.", "c.f.r.", "pub. l."].any (fun tok => containsWordBounded low tok.toList)

private def hasUsReports (cit : List Char) : Bool :=
  let rec go (sawDigit : Bool) : List Char → Bool
    | [] => false
    | ' ' :: 'U' :: '.' :: 'S' :: '.' :: ' ' :: d :: rest =>
      if sawDigit && isAsciiDigit d then true
      else go false ('U' :: '.' :: 'S' :: '.' :: ' ' :: d :: rest)
    | c :: rest => go (isAsciiDigit c) rest
  go false cit

private def auCourtEncodedTokens : List (List Char) :=
  ["clr", "hca", "hcasl", "fca", "fcafc", "fcr", "famca", "famcafc",
   "nswca", "nswcca", "nswsc", "nswlr", "nswr", "sr (nsw)",
   "vsca", "vsc", "vr", "vlr",
   "qca", "qsc", "qd r", "st r qd", "qsr",
   "wasca", "wasc", "war", "walr",
   "sasc", "sascfc", "sasr", "salr",
   "tassc", "tascca", "tasfc", "tascc", "tas r", "tas sr", "tas lr",
   "actsc", "actca", "actlr", "actr",
   "ntsc", "ntca", "ntcca", "ntlr", "ntr",
   "uksc", "ukhl", "ewca", "ewhc", "ukut", "ukpc",
   "hkcfa", "hkcfar", "hkca", "hkcfi", "hkdc",
   "ecli:eu:c", "ecli:eu:t", "case c-", "case t-"].map String.toList

def courtIsEncoded (court cit : List Char) : Bool :=
  if court.isEmpty then true
  else if cit.isEmpty then false
  else
    let lowCit := toLowerAsciiList cit
    let lowCourt := toLowerAsciiList court
    containsWordBounded lowCit lowCourt || hasUsReports cit ||
    auCourtEncodedTokens.any (fun tok => containsWordBounded lowCit tok)

def attachEmbeddedSuffix (y : CleanText) (suffix : Option Char) : CleanText :=
  match suffix with
  | none => y
  | some ch =>
    if h : isCleanChars [ch] = true then CleanText.append y ⟨[ch], h⟩ else y

end CampCite.HarvardAU.Fallback_AGLC_LegalMatch
