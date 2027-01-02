import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames

namespace CampCite.Chicago18.Sections.Ch14_Common

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames

inductive ChicagoSegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  deriving DecidableEq, Repr

def segmentToRun : ChicagoSegment → TextRun
  | .plain t => StyledText.plainRun t
  | .italic t => StyledText.italicRun t

def renderSegments (segs : List ChicagoSegment) : StyledText :=
  StyledText.normalize (segs.map segmentToRun)

def segText : ChicagoSegment → CleanText
  | .plain t | .italic t => t

def nonEmptySegs (segs : List ChicagoSegment) : List ChicagoSegment :=
  segs.filter (fun s => !(segText s).isEmpty)

private def lastNonSpaceRevChars (segs : List ChicagoSegment) : List Char :=
  match (nonEmptySegs segs).getLast? with
  | none => []
  | some s => (segText s).chars.reverse.dropWhile isUnicodeWhitespace

private def rawLastCharOfSegs (segs : List ChicagoSegment) : Option Char :=
  match (nonEmptySegs segs).getLast? with
  | none => none
  | some s => (segText s).chars.getLast?

def endsWithTerminalPunct (segs : List ChicagoSegment) : Bool :=
  match lastNonSpaceRevChars segs with
  | '.' :: _ | '?' :: _ | '!' :: _ => true
  | '"' :: '.' :: _ | '"' :: '?' :: _ | '"' :: '!' :: _ => true
  | _ => false

def endsWithCommaPunct (segs : List ChicagoSegment) : Bool :=
  match lastNonSpaceRevChars segs with
  | ',' :: _ | '"' :: ',' :: _ | '"' :: '.' :: _ | '"' :: '?' :: _ | '"' :: '!' :: _ => true
  | _ => false

def appendSpaceSegs (segs piece : List ChicagoSegment) : List ChicagoSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else
    match rawLastCharOfSegs s with
    | some c => if isUnicodeWhitespace c then s ++ p else s ++ [.plain (ct " ")] ++ p
    | none => s ++ p

def appendCommaSegs (segs piece : List ChicagoSegment) : List ChicagoSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else if endsWithCommaPunct s then
    appendSpaceSegs s p
  else s ++ [.plain (ct ", ")] ++ p

def addCommaPlain (segs : List ChicagoSegment) (opt : Option CleanText) : List ChicagoSegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendCommaSegs segs [.plain t]

def addSpacePlain (segs : List ChicagoSegment) (opt : Option CleanText) : List ChicagoSegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendSpaceSegs segs [.plain t]

private def trimSingleSeg (s : ChicagoSegment) : List ChicagoSegment :=
  let trimmed := stripTrailingCommasClean (segText s)
  if trimmed.isEmpty then []
  else match s with
    | .plain _ => [.plain trimmed]
    | .italic _ => [.italic trimmed]

private def trimTrailingCommasFromSegs : List ChicagoSegment → List ChicagoSegment
  | [] => []
  | [s] => trimSingleSeg s
  | s :: rest =>
    let rest' := trimTrailingCommasFromSegs rest
    if rest'.isEmpty then trimSingleSeg s
    else s :: rest'

private def replaceTrailingQuoteCommaWithPeriod (t : CleanText) : Option CleanText :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '"' :: ',' :: revRest =>
    CleanText.ofChars? (('"' :: '.' :: revRest).reverse)
  | _ => none

private def replaceQuoteCommaInSegs : List ChicagoSegment → Option (List ChicagoSegment)
  | [] => none
  | [s] =>
    (replaceTrailingQuoteCommaWithPeriod (segText s)).map fun t' =>
      match s with
      | .plain _ => [.plain t']
      | .italic _ => [.italic t']
  | s :: rest => (replaceQuoteCommaInSegs rest).map (fun rest' => s :: rest')

def ensureTerminalPeriod (segs : List ChicagoSegment) : List ChicagoSegment :=
  let s := nonEmptySegs segs
  if s.isEmpty then []
  else if endsWithTerminalPunct s then s
  else
    match replaceQuoteCommaInSegs s with
    | some s' => s'
    | none =>
      let cleaned := trimTrailingCommasFromSegs s
      if cleaned.isEmpty then []
      else if endsWithTerminalPunct cleaned then cleaned
      else cleaned ++ [.plain (ct ".")]

def appendPeriodSegs (segs piece : List ChicagoSegment) : List ChicagoSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else appendSpaceSegs (ensureTerminalPeriod s) p

def addPeriodPlain (segs : List ChicagoSegment) (opt : Option CleanText) : List ChicagoSegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendPeriodSegs segs [.plain t]

def appendColonSegs (segs piece : List ChicagoSegment) : List ChicagoSegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else s ++ [.plain (ct ": ")] ++ p

def joinSemiSegs : List (List ChicagoSegment) → List ChicagoSegment
  | [] => []
  | [x] => x
  | x :: xs => x ++ [.plain (ct "; ")] ++ joinSemiSegs xs

def effectiveSuffix (sys : ChicagoSystem) (suffix : Option Char) : Option Char :=
  match sys with
  | .notesBib => none
  | .authorDate => suffix

def preferredLinkText? (r : Chicago18Record) : Option CleanText :=
  match r.doi with
  | some d => some d.raw
  | none => r.url.map NormalizedUrl.raw

def appendOnlineTailNote (segs : List ChicagoSegment) (r : Chicago18Record) : List ChicagoSegment :=
  let s1 := match r.accessedDate with
    | some ad => addCommaPlain segs (some (formatAccessedNote ad))
    | none => segs
  addCommaPlain s1 (preferredLinkText? r)

def appendOnlineTailBib (segs : List ChicagoSegment) (r : Chicago18Record) : List ChicagoSegment :=
  let s1 := match r.accessedDate with
    | some ad => addPeriodPlain segs (some (formatAccessedBib ad))
    | none => segs
  addPeriodPlain s1 (preferredLinkText? r)

def appendPinpointNote (segs : List ChicagoSegment) (pinpoint : Option Locator)
    (fallback : Option Locator) : List ChicagoSegment :=
  addCommaPlain segs (formatOptChicagoLocator (pinpoint <|> fallback))

def parenText? (parts : List (Option CleanText)) : Option CleanText :=
  let xs := parts.filterMap id |>.filter (fun t => !t.isEmpty)
  if xs.isEmpty then none
  else some (concatCleanLinear [ct "(", intercalateCleanLinear (ct ", ") xs, ct ")"])

def formatBibOrAdHead (sys : ChicagoSystem)
    (leadTxt : CleanText) (dateTxt : CleanText) : List ChicagoSegment :=
  let s0 : List ChicagoSegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  match sys with
  | .notesBib => s0
  | .authorDate =>
    if dateTxt.isEmpty then s0
    else appendPeriodSegs s0 [.plain dateTxt]

def formatNoteLeadWithTitle (leadTxt : CleanText) (titleSegs : List ChicagoSegment) :
    List ChicagoSegment :=
  let s0 : List ChicagoSegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  if titleSegs.isEmpty then s0 else appendCommaSegs s0 titleSegs

def formatBibLeadWithTitle (sys : ChicagoSystem) (leadTxt yearTxt : CleanText)
    (titleSegs : List ChicagoSegment) : List ChicagoSegment :=
  if !leadTxt.isEmpty then
    let head := formatBibOrAdHead sys leadTxt yearTxt
    if titleSegs.isEmpty then head else appendPeriodSegs head titleSegs
  else if titleSegs.isEmpty then []
  else match sys with
    | .notesBib => titleSegs
    | .authorDate => appendPeriodSegs titleSegs [.plain yearTxt]

def appendPubDateBib (sys : ChicagoSystem) (segs : List ChicagoSegment)
    (pubOpt : Option CleanText) (nbDate : CleanText)
    (adTail : Option CleanText := none) : List ChicagoSegment :=
  match sys with
  | .notesBib =>
    let pubDate := match pubOpt with
      | some pp => concatCleanLinear [pp, ct ", ", nbDate]
      | none => nbDate
    appendPeriodSegs segs [.plain pubDate]
  | .authorDate =>
    addCommaPlain (addPeriodPlain segs pubOpt) adTail

def containerTitleText? (r : Chicago18Record) : Option CleanText :=
  r.containerTitle.bind fun c =>
    let t := stripStrayTrailingPeriod c.text
    if t.isEmpty then none else some t

def usesItalicShortTitle (r : Chicago18Record) : Bool :=
  match r.chicagoSection with
  | .ch14_book | .ch14_ebook | .ch14_edited_book | .ch14_translated_book | .ch14_multivolume
  | .ch14_report | .ch14_dataset_software | .ch14_legal_case => true
  | .ch14_audiovisual => r.containerTitle.isNone
  | _ => false

private def shortenTitleTokens (toks : List TitleToken) : List TitleToken :=
  let rec go (words : Nat) : List TitleToken → List TitleToken
    | [] => []
    | tok :: rest =>
      match tok with
      | .punct p =>
        if p.chars == [':'] || p.chars == ['—'] then []
        else if words == 0 then tok :: go words rest
        else if words >= 4 then []
        else tok :: go words rest
      | _ =>
        if words >= 4 then []
        else tok :: go (words + 1) rest
  go 0 toks

def renderShortTitleText (r : Chicago18Record) : CleanText :=
  let wt := match r.shortTitle with
    | some st => if st.isEmpty then { tokens := shortenTitleTokens r.title.tokens } else st
    | none => { tokens := shortenTitleTokens r.title.tokens }
  if r.chicagoSection == .ch14_legal_case then
    renderCaseTitleChicago r.titlePreserveCase wt
  else
    renderTitleCaseChicago r.titlePreserveCase wt

/-- CMOS 18th §13.32–13.39 shortened subsequent footnote (`Surname, Short Title, p.`). -/
def formatShortNote (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let (leadCs, _) := effectiveLeadContributors r
  let authTxt := formatShortAuthors r.hasEtAl leadCs
  let titleTxt := renderShortTitleText r
  let locTxt := formatOptChicagoLocator (pinpoint <|> r.locator)
  let base : List ChicagoSegment :=
    match r.chicagoSection with
    | .ch14_legal_case =>
      let s0 := if titleTxt.isEmpty then [] else [.italic titleTxt]
      addCommaPlain s0 locTxt
    | .ch14_statute =>
      let s0 := if titleTxt.isEmpty then [] else [.plain titleTxt]
      addCommaPlain s0 locTxt
    | .ch14_personal_comm =>
      let commDesc := (Core.FormatNormalize.optTrimNonBlank r.genre <|>
        Core.FormatNormalize.optTrimNonBlank r.medium).getD (ct "personal communication")
      let s0 := if authTxt.isEmpty then [] else [.plain authTxt]
      addCommaPlain s0 (some commDesc)
    | .ch14_generative_ai =>
      let toolTxt := if !authTxt.isEmpty then authTxt
        else (Core.FormatNormalize.optTrimNonBlank r.publisher).getD (ct "Generative AI")
      let s0 : List ChicagoSegment := [.plain toolTxt]
      let s1 := if titleTxt.isEmpty then addCommaPlain s0 (some (formatFullDateStatusChicago r.date))
        else appendCommaSegs s0 [.plain (quotePlain titleTxt)]
      addCommaPlain s1 locTxt
    | _ =>
      let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
      let titleSegs : List ChicagoSegment :=
        if titleTxt.isEmpty then []
        else if usesItalicShortTitle r then [.italic titleTxt]
        else if locTxt.isSome then [.plain (quoteWithComma titleTxt)]
        else [.plain (quoteWithPeriod titleTxt)]
      let s1 := appendCommaSegs s0 titleSegs
      addCommaPlain s1 locTxt
  ensureTerminalPeriod base

end CampCite.Chicago18.Sections.Ch14_Common
