import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_Periodicals

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

private def formatVolIssueText (r : Chicago18Record) : Option CleanText :=
  match r.volume.bind cleanVolumeNum?, r.issue.bind cleanIssueNum? with
  | some v, some i => some (concatCleanLinear [v, ct ", no. ", i])
  | some v, none => some v
  | none, some i => some (CleanText.append (ct "no. ") i)
  | none, none => none

private def appendJournalContainer (sys : ChicagoSystem) (segs : List ChicagoSegment)
    (r : Chicago18Record) (locOpt : Option Locator) (isNote : Bool) : List ChicagoSegment :=
  let jTxt := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let s1 := if jTxt.isEmpty then segs
    else if isNote then appendCommaSegs segs [.italic jTxt]
    else appendPeriodSegs segs [.italic jTxt]
  let volIss := formatVolIssueText r
  let s2 := addSpacePlain s1 volIss
  let bothVI := hasVolAndIssue r
  let s3 := match sys with
    | .notesBib =>
      let jDate := formatJournalDateChicago bothVI r.date none
      addSpacePlain s2 (some (concatCleanLinear [ct "(", jDate, ct ")"]))
    | .authorDate =>
      if bothVI then s2
      else match formatMonthDayOfStatus? r.date with
        | some md => addSpacePlain s2 (some (concatCleanLinear [ct "(", md, ct ")"]))
        | none => s2
  match formatOptChicagoLocator locOpt with
  | some locTxt => appendColonSegs s3 [.plain locTxt]
  | none => s3

def formatFullNoteJournal (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let artTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if artTxt.isEmpty then s0 else appendCommaSegs s0 [.plain artTxt]
  let s2 := appendJournalContainer .notesBib s1 r (pinpoint <|> r.locator) true
  ensureTerminalPeriod (appendOnlineTailNote s2 r)

def formatBibEntryJournal (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let artTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if artTxt.isEmpty then head else appendPeriodSegs head [.plain artTxt]
    else if artTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain artTxt]
      | .authorDate => appendPeriodSegs [.plain artTxt] [.plain yearTxt]
  let s1 := appendJournalContainer sys s0 r r.locator false
  ensureTerminalPeriod (appendOnlineTailBib s1 r)

private def formatMagNewsNote (r : Chicago18Record) (pinpoint : Option Locator) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let artTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if artTxt.isEmpty then s0 else appendCommaSegs s0 [.plain artTxt]
  let s2 := match r.containerTitle with
    | some c =>
      let ctTxt := stripStrayTrailingPeriod c.text
      if ctTxt.isEmpty then s1 else appendCommaSegs s1 [.italic ctTxt]
    | none => s1
  let s3 := addCommaPlain s2 (some (formatFullDateStatusChicago r.date none))
  let s4 := appendPinpointNote s3 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s4 r)

private def formatMagNewsBib (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let artTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if artTxt.isEmpty then head else appendPeriodSegs head [.plain artTxt]
    else if artTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain artTxt]
      | .authorDate => appendPeriodSegs [.plain artTxt] [.plain yearTxt]
  let s1 := match r.containerTitle with
    | some c =>
      let ctTxt := stripStrayTrailingPeriod c.text
      if ctTxt.isEmpty then s0 else appendPeriodSegs s0 [.italic ctTxt]
    | none => s0
  let s2 := match sys with
    | .notesBib => addCommaPlain s1 (some (formatFullDateStatusChicago r.date none))
    | .authorDate => addCommaPlain s1 (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def formatFullNoteMagazine (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatMagNewsNote r pinpoint

def formatBibEntryMagazine (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatMagNewsBib sys suffix r

def formatFullNoteNewspaper (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatMagNewsNote r pinpoint

def formatBibEntryNewspaper (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatMagNewsBib sys suffix r

private def reviewClauseSegs (capitalize : Bool) (r : Chicago18Record) : List ChicagoSegment :=
  let revTitle := match r.reviewedWorkTitle with
    | some wt => renderTitleCaseChicago r.titlePreserveCase wt
    | none => CleanText.empty
  let revAuth := formatNoteAuthors false r.reviewedAuthor
  let lead := if capitalize then ct "Review of " else ct "review of "
  if revTitle.isEmpty then
    match r.genre with
    | some g => [.plain g]
    | none => []
  else
    let base : List ChicagoSegment := [.plain lead, .italic revTitle]
    if revAuth.isEmpty then base
    else appendCommaSegs base [.plain (CleanText.append (ct "by ") revAuth)]

def formatFullNoteBookReview (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let s2 := appendCommaSegs s1 (reviewClauseSegs false r)
  let s3 :=
    if r.volume.isSome || r.issue.isSome then
      appendJournalContainer .notesBib s2 r (pinpoint <|> r.locator) true
    else
      let jSeg := match r.containerTitle with
        | some c =>
          let ctTxt := stripStrayTrailingPeriod c.text
          if ctTxt.isEmpty then s2 else appendCommaSegs s2 [.italic ctTxt]
        | none => s2
      let dSeg := addCommaPlain jSeg (some (formatFullDateStatusChicago r.date none))
      appendPinpointNote dSeg pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s3 r)

def formatBibEntryBookReview (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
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
  let s1 := appendPeriodSegs s0 (reviewClauseSegs true r)
  let s2 :=
    if r.volume.isSome || r.issue.isSome then
      appendJournalContainer sys s1 r r.locator false
    else
      let jSeg := match r.containerTitle with
        | some c =>
          let ctTxt := stripStrayTrailingPeriod c.text
          if ctTxt.isEmpty then s1 else appendPeriodSegs s1 [.italic ctTxt]
        | none => s1
      match sys with
      | .notesBib => addCommaPlain jSeg (some (formatFullDateStatusChicago r.date none))
      | .authorDate => addCommaPlain jSeg (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def diagnosePeriodical (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.chicagoSection != .ch14_book_review then
      [missingDiag "MISSING_TITLE" "Periodical record requires a non-empty article title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Periodical record requires a non-empty publication title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Chicago18.Sections.Ch14_Periodicals
