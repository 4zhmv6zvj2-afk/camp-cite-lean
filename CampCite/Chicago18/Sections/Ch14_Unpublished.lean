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
  let s1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.plain titleTxt])
  let genreTxt := r.genre.getD (ct "PhD diss.")
  let instOpt := r.institution <|> r.publisher
  let s2 := addSpacePlain s1 (parenText? [some genreTxt, instOpt, some (formatYearStatusChicago r.date none)])
  let s3 := appendPinpointNote s2 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryThesis (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf)
    (if titleTxt.isEmpty then [] else [.plain titleTxt])
  let genreTxt := r.genre.getD (ct "PhD diss.")
  let s1 := appendPeriodSegs s0 [.plain genreTxt]
  let s2 := addCommaPlain s1 (r.institution <|> r.publisher)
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
  let s1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.plain titleTxt])
  let presLead := match r.conferenceName with
    | some cn => CleanText.append (ct "paper presented at ") cn
    | none => r.genre.getD (ct "unpublished manuscript")
  let s2 := addSpacePlain s1 (parenText? [some presLead, r.conferenceLocation, some (conferenceDateText r)])
  let s3 := appendPinpointNote s2 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryConferencePaper (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf)
    (if titleTxt.isEmpty then [] else [.plain titleTxt])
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
  let s1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.italic titleTxt])
  let s2 := addCommaPlain s1 r.reportNumber
  let orgPub := formatPlacePublisherChicago r.date r.publisherPlace (r.publisher <|> r.institution)
  let s3 := addSpacePlain s2 (parenText? [orgPub, some (formatFullDateStatusChicago r.date none)])
  let s4 := appendPinpointNote s3 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s4 r)

def formatBibEntryReport (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf)
    (if titleTxt.isEmpty then [] else [.italic titleTxt])
  let s1 := addPeriodPlain s0 r.reportNumber
  let orgPub := formatPlacePublisherChicago r.date r.publisherPlace (r.publisher <|> r.institution)
  let s2 := appendPubDateBib sys s1 orgPub (formatFullDateStatusChicago r.date none) (formatMonthDayOfStatus? r.date)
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
