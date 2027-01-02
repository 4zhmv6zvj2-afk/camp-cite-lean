import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_Books

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

private def bookLeadNote (r : Chicago18Record) (forceEdited : Bool) : CleanText × Bool :=
  if forceEdited then
    let eds := if !r.editors.isEmpty then r.editors else r.creators
    (formatLeadEditorsNote r.hasEtAl eds, true)
  else if !r.creators.isEmpty then
    (formatNoteAuthors r.hasEtAl r.creators, false)
  else if !r.editors.isEmpty then
    (formatLeadEditorsNote r.hasEtAl r.editors, true)
  else (CleanText.empty, false)

private def bookLeadBib (r : Chicago18Record) (forceEdited : Bool) : CleanText × Bool :=
  if forceEdited then
    let eds := if !r.editors.isEmpty then r.editors else r.creators
    (formatLeadEditorsBib r.hasEtAl eds, true)
  else if !r.creators.isEmpty then
    (formatBibAuthors r.hasEtAl r.creators, false)
  else if !r.editors.isEmpty then
    (formatLeadEditorsBib r.hasEtAl r.editors, true)
  else (CleanText.empty, false)

private def formatBookBaseNote (r : Chicago18Record) (pinpoint : Option Locator)
    (forceEdited : Bool) (includeMedium : Bool) (includeMultiVol : Bool) : List ChicagoSegment :=
  let (leadTxt, usedEditorsAsLead) := bookLeadNote r forceEdited
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let s0 : List ChicagoSegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.italic titleTxt]
  let s2 :=
    if includeMultiVol then
      match r.volume.bind cleanVolumeNum? with
      | some v =>
        let sV := addCommaPlain s1 (some (CleanText.append (ct "vol. ") v))
        match r.containerTitle with
        | some vt => if vt.text.isEmpty then sV else appendCommaSegs sV [.italic vt.text]
        | none => sV
      | none =>
        match r.totalVolumes with
        | some tv => addCommaPlain s1 (some (CleanText.append tv (ct " vols.")))
        | none => s1
    else
      match r.volume.bind cleanVolumeNum? with
      | some v => addCommaPlain s1 (some (CleanText.append (ct "vol. ") v))
      | none => s1
  let postEds := if usedEditorsAsLead then [] else r.editors
  let s3 := addCommaPlain s2 (formatPostEdTransNote postEds r.translators)
  let s4 := addCommaPlain s3 (r.edition.bind formatEditionChicago?)
  let pubPlaceOpt := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let yearTxt := formatYearStatusChicago r.date none
  let pubParen := parenText? [pubPlaceOpt, some yearTxt]
  let s5 := addSpacePlain s4 pubParen
  let s6 := appendPinpointNote s5 pinpoint r.locator
  let s7 := if includeMedium then addCommaPlain s6 r.medium else s6
  ensureTerminalPeriod (appendOnlineTailNote s7 r)

private def formatBookBaseBib (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record)
    (forceEdited : Bool) (includeMedium : Bool) (includeMultiVol : Bool) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let (leadTxt, usedEditorsAsLead) := bookLeadBib r forceEdited
  let titleTxt := renderTitleCaseChicago r.titlePreserveCase r.title
  let yearTxt := formatAdYearWithOriginal r.date r.originalDate effSuf
  let s0 : List ChicagoSegment :=
    if !leadTxt.isEmpty then
      let head := formatBibOrAdHead sys leadTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.italic titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.italic titleTxt]
      | .authorDate => appendPeriodSegs [.italic titleTxt] [.plain yearTxt]
  let s1 :=
    if includeMultiVol then
      match r.volume.bind cleanVolumeNum? with
      | some v =>
        let sV := addPeriodPlain s0 (some (CleanText.append (ct "Vol. ") v))
        match r.containerTitle with
        | some vt => if vt.text.isEmpty then sV else appendCommaSegs sV [.italic vt.text]
        | none => sV
      | none =>
        match r.totalVolumes with
        | some tv => addPeriodPlain s0 (some (CleanText.append tv (ct " vols.")))
        | none => s0
    else
      match r.volume.bind cleanVolumeNum? with
      | some v => addPeriodPlain s0 (some (CleanText.append (ct "Vol. ") v))
      | none => s0
  let postEds := if usedEditorsAsLead then [] else r.editors
  let s2 := addPeriodPlain s1 (formatPostEdTransBib true postEds r.translators)
  let s3 := addPeriodPlain s2 (r.edition.bind formatEditionChicago?)
  let pubPlaceOpt := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let s4 := match sys with
    | .notesBib =>
      let nbDate := formatYearStatusChicago r.date none
      let pubDate := match pubPlaceOpt with
        | some pp => concatCleanLinear [pp, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s3 [.plain pubDate]
    | .authorDate =>
      addPeriodPlain s3 pubPlaceOpt
  let s5 := if includeMedium then addPeriodPlain s4 r.medium else s4
  ensureTerminalPeriod (appendOnlineTailBib s5 r)

def formatFullNoteBook (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatBookBaseNote r pinpoint false false false

def formatBibEntryBook (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatBookBaseBib sys suffix r false false false

def formatFullNoteEbook (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatBookBaseNote r pinpoint false true false

def formatBibEntryEbook (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatBookBaseBib sys suffix r false true false

def formatFullNoteEditedBook (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatBookBaseNote r pinpoint true false false

def formatBibEntryEditedBook (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatBookBaseBib sys suffix r true false false

def formatFullNoteTranslatedBook (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatBookBaseNote r pinpoint false false false

def formatBibEntryTranslatedBook (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatBookBaseBib sys suffix r false false false

def formatFullNoteMultivolume (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  formatBookBaseNote r pinpoint false false true

def formatBibEntryMultivolume (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  formatBookBaseBib sys suffix r false false true

def formatFullNoteBookChapter (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let chapTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if chapTxt.isEmpty then s0 else appendCommaSegs s0 [.plain chapTxt]
  let s2 := match r.containerTitle with
    | some ctVal =>
      let bt := stripStrayTrailingPeriod ctVal.text
      if bt.isEmpty then s1 else appendCommaSegs s1 [.plain (ct "in "), .italic bt]
    | none => s1
  let s3 := addCommaPlain s2 (formatPostEdTransNote r.editors r.translators)
  let s4 := addCommaPlain s3 (r.edition.bind formatEditionChicago?)
  let s5 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s4 (some (CleanText.append (ct "vol. ") v))
    | none => s4
  let pubPlaceOpt := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let yearTxt := formatYearStatusChicago r.date none
  let s6 := addSpacePlain s5 (parenText? [pubPlaceOpt, some yearTxt])
  let s7 := appendPinpointNote s6 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s7 r)

/-- CMOS 18th §13.104: inclusive chapter page ranges are omitted from bibliography/reference-list entries. -/
def formatBibEntryBookChapter (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let chapTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !authTxt.isEmpty then
      let head := formatBibOrAdHead sys authTxt yearTxt
      if chapTxt.isEmpty then head else appendPeriodSegs head [.plain chapTxt]
    else if chapTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain chapTxt]
      | .authorDate => appendPeriodSegs [.plain chapTxt] [.plain yearTxt]
  let s1 := match r.containerTitle with
    | some ctVal =>
      let bt := stripStrayTrailingPeriod ctVal.text
      if bt.isEmpty then s0 else appendPeriodSegs s0 [.plain (ct "In "), .italic bt]
    | none => s0
  let s2 := addCommaPlain s1 (formatPostEdTransBib false r.editors r.translators)
  let s3 := addPeriodPlain s2 (r.edition.bind formatEditionChicago?)
  let s4 := match r.volume.bind cleanVolumeNum? with
    | some v => addPeriodPlain s3 (some (CleanText.append (ct "Vol. ") v))
    | none => s3
  let pubPlaceOpt := formatPlacePublisherChicago r.date r.publisherPlace r.publisher
  let s5 := match sys with
    | .notesBib =>
      let nbDate := formatYearStatusChicago r.date none
      let pubDate := match pubPlaceOpt with
        | some pp => concatCleanLinear [pp, ct ", ", nbDate]
        | none => nbDate
      appendPeriodSegs s4 [.plain pubDate]
    | .authorDate =>
      addPeriodPlain s4 pubPlaceOpt
  ensureTerminalPeriod (appendOnlineTailBib s5 r)

def diagnoseBook (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Book record requires a non-empty title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_PUBLISHER" "Book record is missing a publisher." r.id .warning]
    else []
  titleDiag ++ pubDiag

def diagnoseBookChapter (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Book chapter record requires a non-empty chapter title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Book chapter record requires a non-empty book title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Chicago18.Sections.Ch14_Books
