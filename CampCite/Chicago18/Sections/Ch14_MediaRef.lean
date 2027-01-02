import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_MediaRef

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

def formatFullNoteAudiovisual (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleRaw := renderTitleCaseChicago r.titlePreserveCase r.title
  let isEpisodic := r.containerTitle.isSome
  let titleSegs : List ChicagoSegment :=
    if titleRaw.isEmpty then []
    else if isEpisodic then [.plain (quoteWithComma titleRaw)]
    else [.italic titleRaw]
  let s1 := formatNoteLeadWithTitle authTxt titleSegs
  let s2 := match containerTitleText? r with
    | some ctTxt => appendCommaSegs s1 [.italic ctTxt]
    | none => s1
  let s3 := addCommaPlain (addCommaPlain s2 r.genre) r.medium
  let pubOpt := r.publisher <|> r.platform
  let dateTxt := formatFullDateStatusChicago r.date none
  let s5 :=
    if isEpisodic then addCommaPlain (addCommaPlain s3 pubOpt) (some dateTxt)
    else addSpacePlain s3 (parenText? [pubOpt, some dateTxt])
  let s6 := appendPinpointNote s5 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s6 r)

def formatBibEntryAudiovisual (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleRaw := renderTitleCaseChicago r.titlePreserveCase r.title
  let isEpisodic := r.containerTitle.isSome
  let titleSegs : List ChicagoSegment :=
    if titleRaw.isEmpty then []
    else if isEpisodic then [.plain (quoteWithPeriod titleRaw)]
    else [.italic titleRaw]
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf) titleSegs
  let s1 := match containerTitleText? r with
    | some ctTxt => appendPeriodSegs s0 [.italic ctTxt]
    | none => s0
  let s3 := addPeriodPlain (addPeriodPlain s1 r.genre) r.medium
  let pubOpt := r.publisher <|> r.platform
  let s4 := appendPubDateBib sys s3 pubOpt (formatFullDateStatusChicago r.date none) (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s4 r)

private def formatVersionText? (capitalize : Bool) (vOpt : Option CleanText) : Option CleanText :=
  vOpt.bind fun v =>
    let v' := Title.trimCollapseClean v
    if v'.isEmpty then none
    else
      let low := v'.chars.map Title.asciiToLower
      if listHasPrefix low "version ".toList || listHasPrefix low "v.".toList || listHasPrefix low "v ".toList then
        some v'
      else
        let pfx := if capitalize then ct "Version " else ct "version "
        some (CleanText.append pfx v')

def formatFullNoteDatasetSoftware (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s1 := formatNoteLeadWithTitle authTxt (if titleTxt.isEmpty then [] else [.italic titleTxt])
  let s2 := addCommaPlain s1 (formatVersionText? false r.version)
  let s3 := addCommaPlain s2 r.medium
  let s4 := addCommaPlain s3 (r.publisher <|> r.institution <|> r.platform)
  let s5 := addCommaPlain s4 (some (formatFullDateStatusChicago r.date none))
  let s6 := appendPinpointNote s5 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s6 r)

def formatBibEntryDatasetSoftware (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s0 := formatBibLeadWithTitle sys authTxt (formatYearStatusChicago r.date effSuf)
    (if titleTxt.isEmpty then [] else [.italic titleTxt])
  let s1 := addPeriodPlain s0 (formatVersionText? true r.version)
  let s2 := addPeriodPlain s1 r.medium
  let pubOpt := r.publisher <|> r.institution <|> r.platform
  let s3 := appendPubDateBib sys s2 pubOpt (formatFullDateStatusChicago r.date none) (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s3 r)

def formatFullNoteEncyclopedia (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let entryTitle := renderTitleCaseChicago r.titlePreserveCase r.title
  let encOpt := containerTitleText? r
  let base : List ChicagoSegment :=
    if authTxt.isEmpty then
      let s0 : List ChicagoSegment := match encOpt with | some e => [.italic e] | none => []
      let s1 := addCommaPlain s0 (r.edition.bind formatEditionChicago?)
      let sv := if entryTitle.isEmpty then none
        else some (CleanText.append (ct "s.v. ") (quoteWithComma entryTitle))
      let s2 := addCommaPlain s1 sv
      let s3 := match r.date with
        | .noDate => s2
        | ds => addCommaPlain s2 (some (formatFullDateStatusChicago ds none))
      appendPinpointNote s3 pinpoint r.locator
    else
      let s1 := formatNoteLeadWithTitle authTxt (if entryTitle.isEmpty then [] else [.plain (quoteWithComma entryTitle)])
      let s2 := match encOpt with
        | some e => appendCommaSegs s1 [.plain (ct "in "), .italic e]
        | none => s1
      let s3 := addCommaPlain s2 (formatPostEdTransNote r.editors r.translators)
      let s4 := addCommaPlain s3 (r.edition.bind formatEditionChicago?)
      let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
      let s5 := addSpacePlain s4 (parenText? [pubPlace, some (formatYearStatusChicago r.date none)])
      appendPinpointNote s5 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote base r)

def formatBibEntryEncyclopedia (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let entryTitle := renderTitleCaseChicago r.titlePreserveCase r.title
  let encOpt := containerTitleText? r
  let yearTxt := formatYearStatusChicago r.date effSuf
  let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let nbDate := formatYearStatusChicago r.date none
  let base : List ChicagoSegment :=
    if authTxt.isEmpty then
      let s0 : List ChicagoSegment := match encOpt with
        | none => []
        | some e =>
          match sys with
          | .notesBib => [.italic e]
          | .authorDate => appendPeriodSegs [.italic e] [.plain yearTxt]
      let s1 := addPeriodPlain s0 (r.edition.bind formatEditionChicago?)
      let sv := if entryTitle.isEmpty then none
        else some (CleanText.append (ct "s.v. ") (quoteWithPeriod entryTitle))
      let s2 := addPeriodPlain s1 sv
      appendPubDateBib sys s2 pubPlace nbDate
    else
      let s1 := formatBibLeadWithTitle sys authTxt yearTxt
        (if entryTitle.isEmpty then [] else [.plain (quoteWithPeriod entryTitle)])
      let s2 := match encOpt with
        | some e => appendPeriodSegs s1 [.plain (ct "In "), .italic e]
        | none => s1
      let s3 := addCommaPlain s2 (formatPostEdTransBib false r.editors r.translators)
      let s4 := addPeriodPlain s3 (r.edition.bind formatEditionChicago?)
      appendPubDateBib sys s4 pubPlace nbDate
  ensureTerminalPeriod (appendOnlineTailBib base r)

def diagnoseMediaRef (r : Chicago18Record) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Media or reference record requires a non-empty title." r.id]
  else []

end CampCite.Chicago18.Sections.Ch14_MediaRef
