import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_LegalSecondary

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

private def legalParen (r : Chicago18Record) (includeYear : Bool) : Option CleanText :=
  let courtPart := r.court <|> r.jurisdiction
  let yearPart := if includeYear then some (formatYearStatusChicago r.date none) else none
  match courtPart, yearPart with
  | some c, some y => some (concatCleanLinear [ct "(", c, ct " ", y, ct ")"])
  | some c, none => some (concatCleanLinear [ct "(", c, ct ")"])
  | none, some y => some (concatCleanLinear [ct "(", y, ct ")"])
  | none, none => none

def formatFullNoteLegalCase (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let caseTxt := renderCaseTitleChicago r.titlePreserveCase r.title
  let s0 : List ChicagoSegment := if caseTxt.isEmpty then [] else [.italic caseTxt]
  let s1 := addCommaPlain s0 r.legalCitation
  let s2 := appendPinpointNote s1 pinpoint r.locator
  let s3 := addSpacePlain s2 (legalParen r true)
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryLegalCase (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let caseTxt := renderCaseTitleChicago r.titlePreserveCase r.title
  let yearTxt := formatYearStatusChicago r.date effSuf
  let base : List ChicagoSegment :=
    match sys with
    | .notesBib =>
      let s0 : List ChicagoSegment := if caseTxt.isEmpty then [] else [.italic caseTxt]
      let s1 := addCommaPlain s0 r.legalCitation
      addSpacePlain s1 (legalParen r true)
    | .authorDate =>
      let s0 : List ChicagoSegment :=
        if caseTxt.isEmpty then []
        else appendPeriodSegs [.italic caseTxt] [.plain yearTxt]
      let s1 := addPeriodPlain s0 r.legalCitation
      addSpacePlain s1 (legalParen r false)
  ensureTerminalPeriod (appendOnlineTailBib base r)

def formatFullNoteStatute (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s0 : List ChicagoSegment := if titleTxt.isEmpty then [] else [.plain titleTxt]
  let s1 := addCommaPlain s0 r.legalCitation
  let s2 := appendPinpointNote s1 pinpoint r.locator
  let s3 := addSpacePlain s2 (legalParen r true)
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryStatute (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let yearTxt := formatYearStatusChicago r.date effSuf
  let base : List ChicagoSegment :=
    match sys with
    | .notesBib =>
      let s0 : List ChicagoSegment := if titleTxt.isEmpty then [] else [.plain titleTxt]
      let s1 := addCommaPlain s0 r.legalCitation
      addSpacePlain s1 (legalParen r true)
    | .authorDate =>
      let s0 : List ChicagoSegment :=
        if titleTxt.isEmpty then []
        else appendPeriodSegs [.plain titleTxt] [.plain yearTxt]
      let s1 := addPeriodPlain s0 r.legalCitation
      addSpacePlain s1 (legalParen r false)
  ensureTerminalPeriod (appendOnlineTailBib base r)

/-- CMOS 18th §14.160: secondary source ("quoted in"). -/
def formatFullNoteSecondary (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let yearTxt := formatYearStatusChicago r.date none
  let secondarySegs : List ChicagoSegment :=
    let b0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
    let b1 := if titleTxt.isEmpty then b0 else appendCommaSegs b0 [.italic titleTxt]
    let b2 := addSpacePlain b1 (parenText? [pubPlace, some yearTxt])
    appendPinpointNote b2 pinpoint r.locator
  let base : List ChicagoSegment :=
    match r.originalSource with
    | some orig =>
      let qLead := concatCleanLinear [stripTrailingCommasClean orig, ct ", quoted in "]
      if secondarySegs.isEmpty then [.plain (stripTrailingCommasClean orig)]
      else [.plain qLead] ++ secondarySegs
    | none =>
      match r.note with
      | some n =>
        let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
        let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain (quotePlain titleTxt)]
        let s2 := match r.originalDate with
          | some od => addSpacePlain s1 (some (concatCleanLinear [ct "(", formatPartialDateChicago od none, ct ")"]))
          | none => s1
        let s3 := appendCommaSegs s2 [.plain (CleanText.append (ct "quoted in ") n)]
        appendPinpointNote s3 pinpoint r.locator
      | none => secondarySegs
  ensureTerminalPeriod (appendOnlineTailNote base r)

def formatBibEntrySecondary (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.italic titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.italic titleTxt]
      | .authorDate => appendPeriodSegs [.italic titleTxt] [.plain yearTxt]
  let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let s1 := match sys with
    | .notesBib =>
      let nbDate := formatYearStatusChicago r.date none
      let pubDate := match pubPlace with
        | some pp => concatCleanLinear [pp, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s0 [.plain pubDate]
    | .authorDate => addPeriodPlain s0 pubPlace
  let s2 := match r.originalSource with
    | some orig => addPeriodPlain s1 (some (CleanText.append (ct "Quoted from ") orig))
    | none => addPeriodPlain s1 r.note
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def diagnoseLegalCase (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Legal case record requires a non-empty case name." r.id]
    else []
  let citeDiag :=
    if r.legalCitation.isNone then
      [missingDiag "MISSING_LEGAL_CITATION" "Legal case record is missing a reporter citation." r.id .warning]
    else []
  titleDiag ++ citeDiag

def diagnoseStatute (r : Chicago18Record) : List Diagnostic :=
  if r.title.isEmpty && r.legalCitation.isNone then
    [missingDiag "MISSING_STATUTE_ID" "Statute record requires a title or statutory citation." r.id]
  else []

def diagnoseSecondary (r : Chicago18Record) : List Diagnostic :=
  if r.title.isEmpty && r.originalSource.isNone then
    [missingDiag "MISSING_TITLE" "Secondary citation record requires a title or original source." r.id]
  else []

end CampCite.Chicago18.Sections.Ch14_LegalSecondary
