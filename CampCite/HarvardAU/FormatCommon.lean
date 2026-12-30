import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates

namespace CampCite.HarvardAU

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates

inductive UNSWSegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  deriving DecidableEq, Repr

namespace FormatCommon

def segmentToRun : UNSWSegment → TextRun
  | .plain t => StyledText.plainRun t
  | .italic t => StyledText.italicRun t

def renderSegments (segs : List UNSWSegment) : StyledText :=
  StyledText.normalize (segs.map segmentToRun)

private def segText : UNSWSegment → CleanText
  | .plain t | .italic t => t

private def nonEmptySegs (segs : List UNSWSegment) : List UNSWSegment :=
  segs.filter (fun s => !(segText s).isEmpty)

private def lastCharOfSegs (segs : List UNSWSegment) : Option Char :=
  match (nonEmptySegs segs).getLast? with
  | none => none
  | some s => (segText s).chars.reverse.dropWhile isUnicodeWhitespace |>.head?

private def rawLastCharOfSegs (segs : List UNSWSegment) : Option Char :=
  match (nonEmptySegs segs).getLast? with
  | none => none
  | some s => (segText s).chars.getLast?

def endsWithTerminalPunct (segs : List UNSWSegment) : Bool :=
  match lastCharOfSegs segs with
  | some '.' | some '?' | some '!' => true
  | _ => false

def appendSpaceSegs (segs piece : List UNSWSegment) : List UNSWSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else
    match rawLastCharOfSegs s with
    | some c => if isUnicodeWhitespace c then s ++ p else s ++ [.plain (ct " ")] ++ p
    | none => s ++ p

def appendCommaSegs (segs piece : List UNSWSegment) : List UNSWSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else
    match lastCharOfSegs s with
    | some ',' =>
      match rawLastCharOfSegs s with
      | some c => if isUnicodeWhitespace c then s ++ p else s ++ [.plain (ct " ")] ++ p
      | none => s ++ [.plain (ct " ")] ++ p
    | _ => s ++ [.plain (ct ", ")] ++ p

def addCommaPlain (segs : List UNSWSegment) (opt : Option CleanText) : List UNSWSegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendCommaSegs segs [.plain t]

def addCommaItalic (segs : List UNSWSegment) (opt : Option CleanText) : List UNSWSegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendCommaSegs segs [.italic t]

private def trimSingleSeg (s : UNSWSegment) : List UNSWSegment :=
  let trimmed := stripTrailingCommasClean (segText s)
  if trimmed.isEmpty then []
  else match s with
    | .plain _ => [.plain trimmed]
    | .italic _ => [.italic trimmed]

private def trimTrailingCommasFromSegs : List UNSWSegment → List UNSWSegment
  | [] => []
  | [s] => trimSingleSeg s
  | s :: rest =>
    let rest' := trimTrailingCommasFromSegs rest
    if rest'.isEmpty then trimSingleSeg s
    else s :: rest'

def ensureTerminalPeriod (segs : List UNSWSegment) : List UNSWSegment :=
  let s := nonEmptySegs segs
  if s.isEmpty then []
  else if endsWithTerminalPunct s then s
  else
    let cleaned := trimTrailingCommasFromSegs s
    if cleaned.isEmpty then []
    else if endsWithTerminalPunct cleaned then cleaned
    else cleaned ++ [.plain (ct ".")]

def normalizePersonUNSW (p : Person) : Person :=
  let p' := Core.FormatNormalize.normalizePerson p
  { p' with
    surname := stripTrailingCommasAndDotsClean p'.surname
    initials := stripTrailingCommasClean p'.initials }

def normalizeOrgUNSW (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripTrailingCommasAndDotsClean o'.name
    parentName := o'.parentName.map stripTrailingCommasAndDotsClean }

/-- UNSW reference-list contributor: `Karskens, G`, `Leeder, SR` (undotted stacked initials). -/
def personRefNameUNSW (p : Person) : CleanText :=
  let p' := normalizePersonUNSW p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let base :=
      if p'.initials.isEmpty then p'.surname
      else if p'.surname.isEmpty then p'.initials
      else CleanText.concat [p'.surname, ct " ", p'.initials]
    match p'.suffix with
    | none => base
    | some suf => CleanText.concat [base, ct ", ", suf]
  else
    let inits := formatInitialsStacked p'.initials
    if p'.surname.isEmpty then inits
    else
      let base :=
        if inits.isEmpty then p'.surname
        else CleanText.concat [p'.surname, ct ", ", inits]
      let withPart := match p'.particle with
        | none => base
        | some part =>
          if inits.isEmpty then CleanText.concat [base, ct ", ", part]
          else CleanText.concat [base, ct " ", part]
      match p'.suffix with
      | none => withPart
      | some suf => CleanText.concat [withPart, ct ", ", suf]

/-- UNSW natural-order contributor for editors/translators: `W Hudson`, `G Bolton`. -/
def personNaturalNameUNSW (p : Person) : CleanText :=
  let p' := normalizePersonUNSW p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let base :=
      if p'.initials.isEmpty then p'.surname
      else if p'.surname.isEmpty then p'.initials
      else CleanText.concat [p'.surname, ct " ", p'.initials]
    match p'.suffix with
    | none => base
    | some suf => CleanText.concat [base, ct " ", suf]
  else
    let inits := formatInitialsStacked p'.initials
    let parts :=
      ([if inits.isEmpty then none else some inits,
        p'.particle,
        if p'.surname.isEmpty then none else some p'.surname]).filterMap id
    let base := CleanText.intercalate (ct " ") parts
    match p'.suffix with
    | none => base
    | some suf => if base.isEmpty then suf else CleanText.concat [base, ct " ", suf]

def contributorRefNameUNSW : Contributor → CleanText
  | .person p => personRefNameUNSW p
  | .organisation o => (normalizeOrgUNSW o).name

def contributorNaturalNameUNSW : Contributor → CleanText
  | .person p => personNaturalNameUNSW p
  | .organisation o => (normalizeOrgUNSW o).name

/-- UNSW contributor list join: `&` before final author, NO Oxford comma, all authors in full. -/
def joinRefAuthorsUNSW (hasEtAl : Bool) (names : List CleanText) : CleanText :=
  let items := names.filter (fun n => !n.isEmpty)
  match items with
  | [] => CleanText.empty
  | [a] => if hasEtAl then CleanText.append a (ct " et al.") else a
  | _ =>
    if hasEtAl then
      concatCleanLinear [intercalateCleanLinear (ct ", ") items, ct " et al."]
    else
      match items.reverse with
      | [] => CleanText.empty
      | [a] => a
      | last :: revInit =>
        let init := revInit.reverse
        concatCleanLinear [intercalateCleanLinear (ct ", ") init, ct " & ", last]

def joinNaturalContributorsUNSW (cs : List Contributor) : Option CleanText :=
  let names := cs.map contributorNaturalNameUNSW |>.filter (fun n => !n.isEmpty)
  let joined := joinRefAuthorsUNSW false names
  if joined.isEmpty then none else some joined

def primaryCreators (r : HarvardAURecord) : List Contributor × Option CleanText :=
  if r.harvardSection.isLegal || r.harvardSection.isTitleLedAV then ([], none)
  else
    let authors := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    if !authors.isEmpty then (authors, none)
    else
      let handleFallback : Option (List Contributor) :=
        if r.harvardSection == .unsw_social_media || r.harvardSection.isAudiovisual then
          (r.handle.bind normalizeHandleUNSW).map fun h =>
            [.person { surname := h, initials := CleanText.empty, isMononym := true }]
        else none
      match handleFallback with
      | some hc => (hc, none)
      | none =>
        let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
        let allowEds :=
          r.harvardSection != .unsw_book_chapter &&
          !r.harvardSection.isConference &&
          !r.harvardSection.isAudiovisual
        if allowEds && !eds.isEmpty then
          (eds, some (if eds.length == 1 then ct "ed." else ct "eds"))
        else ([], none)

def soleOrgAuthorName (r : HarvardAURecord) : Option CleanText :=
  match (primaryCreators r).1 with
  | [.organisation o] =>
    let nm := (normalizeOrgUNSW o).name
    if nm.isEmpty then none else some nm
  | _ => none

def renderTitleVerbatim (r : HarvardAURecord) : CleanText :=
  stripStrayTrailingPeriod (renderTitleMinimal true r.title)

def isRecordItalicTitleInText (r : HarvardAURecord) : Bool :=
  if r.harvardSection == .agps6_other then
    Core.FormatNormalize.isMissingContainer r.containerTitle
  else if r.harvardSection == .unsw_newspaper then
    !Core.FormatNormalize.isMissingContainer r.containerTitle
  else
    r.harvardSection.isItalicTitleInText

private def maxEditionDigits : Nat := 18

private def parseAsciiNat? : List Char → Option Nat
  | [] => none
  | cs =>
    if cs.length > maxEditionDigits then none
    else
      cs.foldlM (fun acc c =>
        if isAsciiDigit c then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

private def ordinalSuffix (n : Nat) : CleanText :=
  let rem100 := n % 100
  if rem100 == 11 || rem100 == 12 || rem100 == 13 then ct "th"
  else match n % 10 with
    | 1 => ct "st"
    | 2 => ct "nd"
    | 3 => ct "rd"
    | _ => ct "th"

private def isEditionSuffixWord (cs : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  low == "edn".toList || low == "edn.".toList ||
  low == "ed".toList || low == "ed.".toList ||
  low == "edition".toList

private def isFirstEditionText (t : CleanText) : Bool :=
  let low := (stripTrailingDotClean t).chars.map Title.asciiToLower
  low == "1".toList || low == "1st".toList || low == "first".toList ||
  low == "1st ed".toList || low == "1st edn".toList ||
  low == "first edition".toList

private def isEditionNoiseChar (c : Char) : Bool :=
  c == ',' || c == ':' || c == ';' || isUnicodeWhitespace c

/-- UNSW edition formatting: `2nd edn` (no dot; omit 1st edition; preserve bare >=1000 years). -/
def formatEditionUNSW? (e : CleanText) : Option CleanText :=
  let t0 := Core.FormatNormalize.stripTrailingWhere isEditionNoiseChar (Title.trimCollapseClean e)
  let t := Core.FormatNormalize.stripTrailingWhere isEditionNoiseChar (stripStrayTrailingPeriod t0)
  if t.isEmpty || isFirstEditionText t then none
  else
    let digits := t.chars.takeWhile isAsciiDigit
    let rest := t.chars.drop digits.length
    match parseAsciiNat? digits with
    | some n =>
      if n == 0 then none
      else
        let lowRest := rest.map Title.asciiToLower
        let (hasOrd, afterOrd) :=
          if listHasPrefix lowRest "st".toList || listHasPrefix lowRest "nd".toList ||
             listHasPrefix lowRest "rd".toList || listHasPrefix lowRest "th".toList then
            (true, some (rest.drop 2))
          else if rest.isEmpty || rest.head? == some ' ' || rest == ['.'] then (false, some rest)
          else (false, none)
        match afterOrd with
        | some tail =>
          let tailTrim := stripSingleTrailingDotChars (tail.dropWhile isUnicodeWhitespace)
          if tailTrim.isEmpty || isEditionSuffixWord tailTrim then
            if !hasOrd && n >= 1000 then some (stripTrailingDotClean t)
            else if n == 1 then none
            else some (CleanText.concat [CleanText.ofNat n, ordinalSuffix n, ct " edn"])
          else some (stripTrailingDotClean t)
        | none => some (stripTrailingDotClean t)
    | none => some (stripTrailingDotClean t)

private def stripPrefixesCI (prefixes : List (List Char)) (t : CleanText) : Option CleanText :=
  let t1 := Title.trimCollapseClean t
  let low := t1.chars.map Title.asciiToLower
  let trimmed := match prefixes.find? (fun p => listHasPrefix low p) with
    | some p => (t1.chars.drop p.length).dropWhile isUnicodeWhitespace
    | none => t1.chars
  match CleanText.ofChars? trimmed with
  | some c =>
    let c' := stripStrayTrailingPeriod (Title.trimCollapseClean c)
    if c'.isEmpty then none else some c'
  | none => none

def cleanVolumeNum? (v : CleanText) : Option CleanText :=
  let prefs := ["volumes ", "volume ", "vols.", "vols ", "vol.", "vol "].map String.toList
  stripPrefixesCI prefs v

def cleanIssueNum? (i : CleanText) : Option CleanText :=
  let prefs := ["issue ", "iss.", "iss ", "no.", "no ", "#"].map String.toList
  stripPrefixesCI prefs i

def cleanArticleNum? (a : CleanText) : Option CleanText :=
  let prefs :=
    ["article no.", "article number ", "article ", "art.", "art "].map String.toList
  stripPrefixesCI prefs a

def translatedTitleOpt (r : HarvardAURecord) : Option CleanText :=
  r.translatedTitle.bind fun tt =>
    let t := Title.trimCollapseClean tt
    if t.isEmpty then none else some (CleanText.concat [ct "[", t, ct "]"])

def resolveBracketDescriptor (r : HarvardAURecord) (defaultLabel : CleanText) : CleanText :=
  let fromGenre := cleanGenre? r.genre
  let fromDesc := cleanGenre? r.descriptors.head?
  capitalizeFirstPreserveBrand (fromGenre.orElse (fun _ => fromDesc) |>.getD defaultLabel)

/-- UNSW author + unparenthesized `Year,` head. Returns `(segments, hasCreators)`. -/
def authorYearHead (r : HarvardAURecord) (yearDisplay : CleanText)
    (periodAfterAuthor : Bool := false) : List UNSWSegment × Bool :=
  let (creators, roleOpt) := primaryCreators r
  if creators.isEmpty then ([], false)
  else
    let names := creators.map contributorRefNameUNSW
    let authText := joinRefAuthorsUNSW r.hasEtAl names
    if authText.isEmpty then ([], false)
    else
      match roleOpt with
      | some roleLbl =>
        let sep := if periodAfterAuthor then ct "). " else ct ") "
        ([.plain (CleanText.concat [authText, ct " (", roleLbl, sep, yearDisplay, ct ","])], true)
      | none =>
        if periodAfterAuthor then
          let withDot := ensureTerminalPeriod [.plain authText]
          (withDot ++ [.plain (CleanText.concat [ct " ", yearDisplay, ct ","])], true)
        else
          ([.plain (CleanText.concat [authText, ct " ", yearDisplay, ct ","])], true)

def appendTitleAndYear (head : List UNSWSegment) (r : HarvardAURecord)
    (title yearDisplay : CleanText) (hasCreators italic quoted : Bool) : List UNSWSegment :=
  let withTitle :=
    if title.isEmpty then head
    else
      let titleSeg :=
        if quoted then UNSWSegment.plain (CleanText.concat [ct "'", title, ct "'"])
        else if italic then UNSWSegment.italic title
        else UNSWSegment.plain title
      let s1 := appendSpaceSegs head [titleSeg]
      match translatedTitleOpt r with
      | some tt => appendSpaceSegs s1 [.plain tt]
      | none => s1
  if hasCreators then withTitle
  else appendSpaceSegs withTitle [.plain yearDisplay]

def appendPublisherPlace (segs : List UNSWSegment)
    (pub place : Option CleanText) : List UNSWSegment :=
  let s1 := addCommaPlain segs (pub.map stripStrayTrailingPeriod)
  addCommaPlain s1 (place.map stripStrayTrailingPeriod)

private def validAccessedAU? (r : HarvardAURecord) : Option CleanText :=
  r.accessedDate.bind fun d => if d.isValid then some (formatAccessedDateAU d) else none

/-- UNSW online tail: `, DOI:10.xxxx` (with `accessed` for dynamic web or `unsw_book`) or `, accessed Day Month Year, <URL>`. -/
def appendOnlineTail (segs : List UNSWSegment) (r : HarvardAURecord) : List UNSWSegment :=
  let accessedOpt := validAccessedAU? r
  match r.doi with
  | some d =>
    let s1 :=
      if r.isDynamicWeb || r.harvardSection == .unsw_book then
        match accessedOpt with
        | some acc => addCommaPlain segs (some (CleanText.append (ct "accessed ") acc))
        | none => segs
      else segs
    addCommaPlain s1 (some (CleanText.append (ct "DOI:") (displayDoiClean d.raw)))
  | none =>
    match r.url with
    | some u =>
      let safeUrl := encodeAngleBracketsUrl u.raw
      let s1 := match accessedOpt with
        | some acc => addCommaPlain segs (some (CleanText.append (ct "accessed ") acc))
        | none => segs
      addCommaPlain s1 (some (CleanText.concat [ct "<", safeUrl, ct ">"]))
    | none => segs

def appendArchiveOrOnlineTail (segs : List UNSWSegment) (r : HarvardAURecord) : List UNSWSegment :=
  let archOpt := r.archive.bind fun a =>
    let t := stripStrayTrailingPeriod a
    if t.isEmpty then none else some t
  match r.doi, r.url, archOpt with
  | none, none, some arch =>
    match validAccessedAU? r with
    | some acc => addCommaPlain segs (some (CleanText.concat [ct "accessed ", acc, ct " from ", arch]))
    | none => addCommaPlain segs (some arch)
  | _, _, _ => appendOnlineTail segs r

def finishEntry (segs : List UNSWSegment) (r : HarvardAURecord) : List UNSWSegment :=
  ensureTerminalPeriod (appendOnlineTail segs r)

def missingDiag (code msg : String) (id : RecordId) (sev : Severity := .error)
    (hc : isCleanChars code.toList = true := by decide)
    (hm : isCleanChars msg.toList = true := by decide) : Diagnostic :=
  { code := ct code hc, severity := sev, recordId := some id, message := ct msg hm }

end FormatCommon

end CampCite.HarvardAU
