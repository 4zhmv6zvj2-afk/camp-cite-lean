import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_Unpublished

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

def formatFullNoteThesis (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := quotePlain (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let genreTxt := r.genre.getD (ct "PhD diss.")
  let instOpt := r.institution <|> r.publisher
  let yearTxt := formatYearStatusChicago r.date none
  let s2 := addSpacePlain s1 (parenText? [some genreTxt, instOpt, some yearTxt])
  let s3 := appendPinpointNote s2 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryThesis (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.plain titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain titleTxt]
      | .authorDate => appendPeriodSegs [.plain titleTxt] [.plain yearTxt]
  let genreTxt := r.genre.getD (ct "PhD diss.")
  let instOpt := r.institution <|> r.publisher
  let s1 := appendPeriodSegs s0 [.plain genreTxt]
  let s2 := addCommaPlain s1 instOpt
  let s3 := match sys with
    | .notesBib => addCommaPlain s2 (some (formatYearStatusChicago r.date none))
    | .authorDate => s2
  ensureTerminalPeriod (appendOnlineTailBib s3 r)

private def conferenceDateText (r : Chicago18Record) : CleanText :=
  match r.conferenceDate with
  | some cd => formatPartialDateChicago cd none
  | none => formatFullDateStatusChicago r.date none

private def conferenceMonthDay? (r : Chicago18Record) : Option CleanText :=
  match r.conferenceDate with
  | some cd => formatMonthDayOnly? cd
  | none => formatMonthDayOfStatus? r.date

def formatFullNoteConferencePaper (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := quotePlain (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let presLead := match r.conferenceName with
    | some cn => CleanText.append (ct "paper presented at ") cn
    | none => r.genre.getD (ct "unpublished manuscript")
  let confDate := conferenceDateText r
  let s2 := addSpacePlain s1 (parenText? [some presLead, r.conferenceLocation, some confDate])
  let s3 := appendPinpointNote s2 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryConferencePaper (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.plain titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain titleTxt]
      | .authorDate => appendPeriodSegs [.plain titleTxt] [.plain yearTxt]
  let presLead := match r.conferenceName with
    | some cn => CleanText.append (ct "Paper presented at ") cn
    | none => r.genre.getD (ct "Unpublished manuscript")
  let s1 := appendPeriodSegs s0 [.plain presLead]
  let s2 := addCommaPlain s1 r.conferenceLocation
  let s3 := match sys with
    | .notesBib => addCommaPlain s2 (some (conferenceDateText r))
    | .authorDate => addCommaPlain s2 (conferenceMonthDay? r)
  ensureTerminalPeriod (appendOnlineTailBib s3 r)

def formatFullNoteReport (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.italic titleTxt]
  let s2 := addCommaPlain s1 r.reportNumber
  let orgPub := formatPlacePublisherChicago r.date r.publisherPlace (r.publisher <|> r.institution)
  let dateTxt := formatFullDateStatusChicago r.date none
  let s3 := addSpacePlain s2 (parenText? [orgPub, some dateTxt])
  let s4 := appendPinpointNote s3 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s4 r)

def formatBibEntryReport (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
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
  let s1 := addPeriodPlain s0 r.reportNumber
  let orgPub := formatPlacePublisherChicago r.date r.publisherPlace (r.publisher <|> r.institution)
  let s2 := match sys with
    | .notesBib =>
      let nbDate := formatFullDateStatusChicago r.date none
      let pubDate := match orgPub with
        | some pp => concatCleanLinear [pp, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s1 [.plain pubDate]
    | .authorDate =>
      let sPub := addPeriodPlain s1 orgPub
      addCommaPlain sPub (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def diagnoseThesis (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Thesis record requires a non-empty title." r.id]
    else []
  let instDiag :=
    if r.institution.isNone && r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION" "Thesis record is missing a degree-granting institution." r.id .warning]
    else []
  titleDiag ++ instDiag

def diagnoseConferencePaper (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Conference paper record requires a non-empty title." r.id]
    else []
  let confDiag :=
    if r.conferenceName.isNone then
      [missingDiag "MISSING_CONFERENCE" "Conference paper record is missing a conference name." r.id .warning]
    else []
  titleDiag ++ confDiag

def diagnoseReport (r : Chicago18Record) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Report record requires a non-empty title." r.id]
  else []

end CampCite.Chicago18.Sections.Ch14_Unpublished
