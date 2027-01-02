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
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let isEpisodic := r.containerTitle.isSome
  let s1 :=
    if titleRaw.isEmpty then s0
    else if isEpisodic then appendCommaSegs s0 [.plain (quoteWithComma titleRaw)]
    else appendCommaSegs s0 [.italic titleRaw]
  let s2 := match r.containerTitle with
    | some c =>
      let ctTxt := stripStrayTrailingPeriod c.text
      if ctTxt.isEmpty then s1 else appendCommaSegs s1 [.italic ctTxt]
    | none => s1
  let s3 := addCommaPlain s2 r.genre
  let s4 := addCommaPlain s3 r.medium
  let pubOpt := r.publisher <|> r.platform
  let dateTxt := formatFullDateStatusChicago r.date none
  let s5 :=
    if isEpisodic then
      let sPub := addCommaPlain s4 pubOpt
      addCommaPlain sPub (some dateTxt)
    else
      addSpacePlain s4 (parenText? [pubOpt, some dateTxt])
  let s6 := appendPinpointNote s5 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s6 r)

def formatBibEntryAudiovisual (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let titleRaw := renderTitleCaseChicago r.titlePreserveCase r.title
  let isEpisodic := r.containerTitle.isSome
  let yearTxt := formatYearStatusChicago r.date effSuf
  let titleSegs : List ChicagoSegment :=
    if titleRaw.isEmpty then []
    else if isEpisodic then [.plain (quoteWithPeriod titleRaw)]
    else [.italic titleRaw]
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      appendPeriodSegs head titleSegs
    else if titleSegs.isEmpty then []
    else match sys with
      | .notesBib => titleSegs
      | .authorDate => appendPeriodSegs titleSegs [.plain yearTxt]
  let s1 := match r.containerTitle with
    | some c =>
      let ctTxt := stripStrayTrailingPeriod c.text
      if ctTxt.isEmpty then s0 else appendPeriodSegs s0 [.italic ctTxt]
    | none => s0
  let s2 := addPeriodPlain s1 r.genre
  let s3 := addPeriodPlain s2 r.medium
  let pubOpt := r.publisher <|> r.platform
  let s4 := match sys with
    | .notesBib =>
      let nbDate := formatFullDateStatusChicago r.date none
      let pubDate := match pubOpt with
        | some p => concatCleanLinear [p, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s3 [.plain pubDate]
    | .authorDate =>
      let sPub := addPeriodPlain s3 pubOpt
      addCommaPlain sPub (formatMonthDayOfStatus? r.date)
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
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.italic titleTxt]
  let s2 := addCommaPlain s1 (formatVersionText? false r.version)
  let s3 := addCommaPlain s2 r.medium
  let pubOpt := r.publisher <|> r.institution <|> r.platform
  let s4 := addCommaPlain s3 pubOpt
  let s5 := addCommaPlain s4 (some (formatFullDateStatusChicago r.date none))
  let s6 := appendPinpointNote s5 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s6 r)

def formatBibEntryDatasetSoftware (sys : ChicagoSystem) (suffix : Option Char)
    (r : Chicago18Record) : List ChicagoSegment :=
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
  let s1 := addPeriodPlain s0 (formatVersionText? true r.version)
  let s2 := addPeriodPlain s1 r.medium
  let pubOpt := r.publisher <|> r.institution <|> r.platform
  let s3 := match sys with
    | .notesBib =>
      let nbDate := formatFullDateStatusChicago r.date none
      let pubDate := match pubOpt with
        | some p => concatCleanLinear [p, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s2 [.plain pubDate]
    | .authorDate =>
      let sPub := addPeriodPlain s2 pubOpt
      addCommaPlain sPub (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s3 r)

def formatFullNoteEncyclopedia (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let entryTitle := renderTitleCaseChicago r.titlePreserveCase r.title
  let encTitle := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let base : List ChicagoSegment :=
    if authTxt.isEmpty then
      let s0 : List ChicagoSegment := if encTitle.isEmpty then [] else [.italic encTitle]
      let s1 := addCommaPlain s0 (r.edition.bind formatEditionChicago?)
      let sv := if entryTitle.isEmpty then none
        else some (CleanText.append (ct "s.v. ") (quoteWithComma entryTitle))
      let s2 := addCommaPlain s1 sv
      let s3 := match r.date with
        | .noDate => s2
        | ds => addCommaPlain s2 (some (formatFullDateStatusChicago ds none))
      appendPinpointNote s3 pinpoint r.locator
    else
      let s0 : List ChicagoSegment := [.plain authTxt]
      let s1 := if entryTitle.isEmpty then s0 else appendCommaSegs s0 [.plain (quoteWithComma entryTitle)]
      let s2 := if encTitle.isEmpty then s1 else appendCommaSegs s1 [.plain (ct "in "), .italic encTitle]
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
  let encTitle := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let yearTxt := formatYearStatusChicago r.date effSuf
  let base : List ChicagoSegment :=
    if authTxt.isEmpty then
      let s0 : List ChicagoSegment :=
        if encTitle.isEmpty then []
        else match sys with
          | .notesBib => [.italic encTitle]
          | .authorDate => appendPeriodSegs [.italic encTitle] [.plain yearTxt]
      let s1 := addPeriodPlain s0 (r.edition.bind formatEditionChicago?)
      let sv := if entryTitle.isEmpty then none
        else some (CleanText.append (ct "s.v. ") (quoteWithPeriod entryTitle))
      let s2 := addPeriodPlain s1 sv
      let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
      match sys with
      | .notesBib =>
        let nbDate := formatYearStatusChicago r.date none
        let pubDate := match pubPlace with
          | some pp => concatCleanLinear [pp, ct ", ", nbDate]
          | none => nbDate
        appendPeriodSegs s2 [.plain pubDate]
      | .authorDate => addPeriodPlain s2 pubPlace
    else
      let head := formatBibOrAdHead sys authTxt yearTxt
      let s1 := if entryTitle.isEmpty then head else appendPeriodSegs head [.plain (quoteWithPeriod entryTitle)]
      let s2 := if encTitle.isEmpty then s1 else appendPeriodSegs s1 [.plain (ct "In "), .italic encTitle]
      let s3 := addCommaPlain s2 (formatPostEdTransBib false r.editors r.translators)
      let s4 := addPeriodPlain s3 (r.edition.bind formatEditionChicago?)
      let pubPlace := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
      match sys with
      | .notesBib =>
        let nbDate := formatYearStatusChicago r.date none
        let pubDate := match pubPlace with
          | some pp => concatCleanLinear [pp, ct ", ", nbDate]
          | none => nbDate
        appendPeriodSegs s4 [.plain pubDate]
      | .authorDate => addPeriodPlain s4 pubPlace
  ensureTerminalPeriod (appendOnlineTailBib base r)

def diagnoseMediaRef (r : Chicago18Record) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Media or reference record requires a non-empty title." r.id]
  else []

end CampCite.Chicago18.Sections.Ch14_MediaRef
