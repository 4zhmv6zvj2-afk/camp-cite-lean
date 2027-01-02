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

private def formatLegalBaseNote (r : Chicago18Record) (pinpoint : Option Locator)
    (titleSegs : List ChicagoSegment) : List ChicagoSegment :=
  let s1 := addCommaPlain titleSegs r.legalCitation
  let s2 := appendPinpointNote s1 pinpoint r.locator
  let s3 := addSpacePlain s2 (legalParen r true)
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

private def formatLegalBaseBib (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record)
    (titleSegs : List ChicagoSegment) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let yearTxt := formatYearStatusChicago r.date effSuf
  let base : List ChicagoSegment :=
    match sys with
    | .notesBib =>
      addSpacePlain (addCommaPlain titleSegs r.legalCitation) (legalParen r true)
    | .authorDate =>
      let s0 := if titleSegs.isEmpty then [] else appendPeriodSegs titleSegs [.plain yearTxt]
      addSpacePlain (addPeriodPlain s0 r.legalCitation) (legalParen r false)
  ensureTerminalPeriod (appendOnlineTailBib base r)

def formatFullNoteLegalCase (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let caseTxt := renderCaseTitleChicago r.titlePreserveCase r.title
  formatLegalBaseNote r pinpoint (if caseTxt.isEmpty then [] else [.italic caseTxt])

def formatBibEntryLegalCase (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let caseTxt := renderCaseTitleChicago r.titlePreserveCase r.title
  formatLegalBaseBib sys suffix r (if caseTxt.isEmpty then [] else [.italic caseTxt])

def formatFullNoteStatute (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  formatLegalBaseNote r pinpoint (if titleTxt.isEmpty then [] else [.plain titleTxt])

def formatBibEntryStatute (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  formatLegalBaseBib sys suffix r (if titleTxt.isEmpty then [] else [.plain titleTxt])

/-- CMOS 18th §14.160: secondary source ("quoted in"). -/
def formatFullNoteSecondary (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let yearTxt := formatYearStatusChicago r.date none
  let secondarySegs : List ChicagoSegment :=
    let b1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.italic titleTxt])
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
        let s1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.plain (quotePlain titleTxt)])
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
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf)
    (if titleTxt.isEmpty then [] else [.italic titleTxt])
  let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let s1 := appendPubDateBib sys s0 pubPlace (formatYearStatusChicago r.date none)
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
