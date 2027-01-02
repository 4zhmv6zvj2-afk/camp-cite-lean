import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates

namespace CampCite.IEEE

open CampCite.Core
open CampCite.IEEE.FormatText

inductive IEEESegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  deriving DecidableEq, Repr

namespace FormatCommon

def segmentToRun : IEEESegment → TextRun
  | .plain t => StyledText.plainRun t
  | .italic t => StyledText.italicRun t

def renderSegments (segs : List IEEESegment) : StyledText :=
  StyledText.normalize (segs.map segmentToRun)

private def segText : IEEESegment → CleanText
  | .plain t | .italic t => t

private def nonEmptySegs (segs : List IEEESegment) : List IEEESegment :=
  segs.filter (fun s => !(segText s).isEmpty)

private def lastNonSpaceRevChars (segs : List IEEESegment) : List Char :=
  match (nonEmptySegs segs).getLast? with
  | none => []
  | some s => (segText s).chars.reverse.dropWhile isUnicodeWhitespace

private def rawLastCharOfSegs (segs : List IEEESegment) : Option Char :=
  match (nonEmptySegs segs).getLast? with
  | none => none
  | some s => (segText s).chars.getLast?

def endsWithTerminalPunct (segs : List IEEESegment) : Bool :=
  match lastNonSpaceRevChars segs with
  | '.' :: _ | '?' :: _ | '!' :: _ => true
  | '"' :: '.' :: _ | '"' :: '?' :: _ | '"' :: '!' :: _ => true
  | _ => false

private def endsWithCommaPunct (segs : List IEEESegment) : Bool :=
  match lastNonSpaceRevChars segs with
  | ',' :: _ | '"' :: ',' :: _ | '"' :: '?' :: _ | '"' :: '!' :: _ => true
  | _ => false

def appendSpaceSegs (segs piece : List IEEESegment) : List IEEESegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else
    match rawLastCharOfSegs s with
    | some c => if isUnicodeWhitespace c then s ++ p else s ++ [.plain (ct " ")] ++ p
    | none => s ++ p

def appendCommaSegs (segs piece : List IEEESegment) : List IEEESegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else if endsWithCommaPunct s then
    match rawLastCharOfSegs s with
    | some c => if isUnicodeWhitespace c then s ++ p else s ++ [.plain (ct " ")] ++ p
    | none => s ++ [.plain (ct " ")] ++ p
  else s ++ [.plain (ct ", ")] ++ p

def addCommaPlain (segs : List IEEESegment) (opt : Option CleanText) : List IEEESegment :=
  match opt with
  | none => segs
  | some t => if t.isEmpty then segs else appendCommaSegs segs [.plain t]

private def trimSingleSeg (s : IEEESegment) : List IEEESegment :=
  let trimmed := stripTrailingCommasClean (segText s)
  if trimmed.isEmpty then []
  else match s with
    | .plain _ => [.plain trimmed]
    | .italic _ => [.italic trimmed]

private def trimTrailingCommasFromSegs : List IEEESegment → List IEEESegment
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

private def replaceQuoteCommaInSegs : List IEEESegment → Option (List IEEESegment)
  | [] => none
  | [s] =>
    (replaceTrailingQuoteCommaWithPeriod (segText s)).map fun t' =>
      match s with
      | .plain _ => [.plain t']
      | .italic _ => [.italic t']
  | s :: rest => (replaceQuoteCommaInSegs rest).map (fun rest' => s :: rest')

def ensureTerminalPeriod (segs : List IEEESegment) : List IEEESegment :=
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

def appendPeriodSegs (segs piece : List IEEESegment) : List IEEESegment :=
  let s := nonEmptySegs segs
  let p := nonEmptySegs piece
  if p.isEmpty then s
  else if s.isEmpty then p
  else appendSpaceSegs (ensureTerminalPeriod s) p

def joinNamesIEEE (hasEtAl : Bool) (names : List CleanText) : CleanText :=
  let items := names.filter (fun n => !n.isEmpty)
  match items with
  | [] => CleanText.empty
  | [a] => if hasEtAl then CleanText.append a (ct " et al.") else a
  | first :: rest =>
    if hasEtAl || items.length >= 7 then
      CleanText.append first (ct " et al.")
    else
      match rest with
      | [b] => concatCleanLinear [first, ct " and ", b]
      | _ =>
        match items.reverse with
        | [] => CleanText.empty
        | [a] => a
        | last :: revInit =>
          concatCleanLinear [intercalateCleanLinear (ct ", ") revInit.reverse, ct ", and ", last]

def joinContributorsIEEE (hasEtAl : Bool) (cs : List Contributor) : CleanText :=
  joinNamesIEEE hasEtAl (cs.map contributorIEEE)

def isSingleOrgCreator : List Contributor → Bool
  | [.organisation _] => true
  | _ => false

def formatEditorsWithLabel (cs : List Contributor) : Option CleanText :=
  let names := cs.map contributorIEEE |>.filter (fun n => !n.isEmpty)
  match names with
  | [] => none
  | [a] => some (concatCleanLinear [a, ct ", Ed."])
  | _ =>
    let joined := joinNamesIEEE false names
    some (concatCleanLinear [joined, ct ", Eds."])

def formatTranslatorsIEEE (cs : List Contributor) : Option CleanText :=
  let names := cs.map contributorIEEE |>.filter (fun n => !n.isEmpty)
  if names.isEmpty then none
  else some (CleanText.append (ct "trans. ") (joinNamesIEEE false names))

def formatPlacePublisher (place pub langOpt : Option CleanText) : Option CleanText :=
  let pOpt := place.map stripTrailingCommasClean |>.bind (fun t => if t.isEmpty then none else some t)
  let bOpt := pub.map stripTrailingCommasClean |>.bind (fun t => if t.isEmpty then none else some t)
  let base? := match pOpt, bOpt with
    | some p, some b => some (concatCleanLinear [p, ct ": ", b])
    | none, some b => some b
    | some p, none => some p
    | none, none => none
  match base?, langOpt with
  | some base, some lang =>
    if lang.isEmpty then some base
    else some (concatCleanLinear [base, ct " (in ", lang, ct ")"])
  | base?, _ => base?

def authorQuotedTitleSegs (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  if authTxt.isEmpty then
    if titleTxt.isEmpty then [] else [.plain titleTxt]
  else if titleTxt.isEmpty then [.plain authTxt]
  else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]

def leadParenDateSegs (r : IEEERecord) : List IEEESegment :=
  let leadTxt :=
    match r.institution with
    | some inst => inst
    | none =>
      let auth := joinContributorsIEEE r.hasEtAl r.creators
      if !auth.isEmpty then auth
      else r.publisher.getD CleanText.empty
  let s0 : List IEEESegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  appendPeriodSegs s0 [.plain (FormatDates.formatDateInParensIEEE r.date r.pubStatus)]

def formatManualOrHandbookPrint (r : IEEERecord) (extra? : Option CleanText) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.italic titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (CleanText.append authTxt (ct ", ")), .italic titleTxt]
  let s1 := addCommaPlain s0 (r.edition.bind formatEditionIEEE?)
  let s2 := addCommaPlain s1 (r.publisher <|> r.institution)
  let s3 := addCommaPlain s2 r.publisherPlace
  let s4 := addCommaPlain s3 r.series
  let s5 := addCommaPlain s4 r.reportNumber
  let s6 := addCommaPlain s5 extra?
  let (dateTxt, isNoDate) := FormatDates.formatDateStatusIEEE r.date r.pubStatus
  let s7 :=
    if isNoDate then appendPeriodSegs s6 [.plain dateTxt]
    else addCommaPlain s6 (some dateTxt)
  addCommaPlain s7 (formatOptIEEELocator r.locator)

end FormatCommon

end CampCite.IEEE
