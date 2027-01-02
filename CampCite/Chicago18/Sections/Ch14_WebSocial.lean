import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Sections.Ch14_Common

namespace CampCite.Chicago18.Sections.Ch14_WebSocial

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

private def siteNameOf (r : Chicago18Record) : Option CleanText :=
  match r.containerTitle with
  | some c =>
    let t := stripStrayTrailingPeriod c.text
    if t.isEmpty then r.publisher else some t
  | none => r.publisher

private def hasBlogWord (t : CleanText) : Bool :=
  containsSublist (t.chars.map Title.asciiToLower) "blog".toList

private def formatHandleSuffix (hOpt : Option CleanText) : Option CleanText :=
  hOpt.bind fun h =>
    let h' := Title.trimCollapseClean h
    if h'.isEmpty then none
    else if h'.chars.head? == some '(' then some h'
    else some (concatCleanLinear [ct "(", h', ct ")"])

def formatFullNoteWebsite (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let s2 := addCommaPlain s1 (siteNameOf r)
  let s3 := match r.date with
    | .noDate => s2
    | ds => addCommaPlain s2 (some (formatFullDateStatusChicago ds none))
  let s4 := appendPinpointNote s3 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s4 r)

def formatBibEntryWebsite (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let siteOpt := siteNameOf r
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let (leadTxt, usedSiteAsLead) :=
    if !authTxt.isEmpty then (authTxt, false)
    else match siteOpt with
      | some st => (st, true)
      | none => (CleanText.empty, false)
  let s0 : List ChicagoSegment :=
    if !leadTxt.isEmpty then
      let head := formatBibOrAdHead sys leadTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.plain titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain titleTxt]
      | .authorDate => appendPeriodSegs [.plain titleTxt] [.plain yearTxt]
  let s1 := if usedSiteAsLead then s0 else addPeriodPlain s0 siteOpt
  let s2 := match sys with
    | .notesBib =>
      match r.date with
      | .noDate => s1
      | ds => addPeriodPlain s1 (some (formatFullDateStatusChicago ds none))
    | .authorDate =>
      if usedSiteAsLead then addPeriodPlain s1 (formatMonthDayOfStatus? r.date)
      else addCommaPlain s1 (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def formatFullNoteBlog (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let s2 := match siteNameOf r with
    | some bn =>
      let bSegs : List ChicagoSegment :=
        if hasBlogWord bn then [.italic bn]
        else [.italic bn, .plain (ct " (blog)")]
      appendCommaSegs s1 bSegs
    | none => s1
  let s3 := match r.date with
    | .noDate => s2
    | ds => addCommaPlain s2 (some (formatFullDateStatusChicago ds none))
  let s4 := appendPinpointNote s3 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s4 r)

def formatBibEntryBlog (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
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
  let s1 := match siteNameOf r with
    | some bn =>
      let bSegs : List ChicagoSegment :=
        if hasBlogWord bn then [.italic bn]
        else [.italic bn, .plain (ct " (blog)")]
      appendPeriodSegs s0 bSegs
    | none => s0
  let s2 := match sys with
    | .notesBib =>
      match r.date with
      | .noDate => s1
      | ds => addCommaPlain s1 (some (formatFullDateStatusChicago ds none))
    | .authorDate => addCommaPlain s1 (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s2 r)

def formatFullNoteSocial (r : Chicago18Record) (pinpoint : Option Locator := none) : List ChicagoSegment :=
  let authTxt := formatNoteAuthors r.hasEtAl r.creators
  let handleOpt := formatHandleSuffix r.handle
  let leadTxt := match authTxt.isEmpty, handleOpt with
    | false, some h => concatCleanLinear [authTxt, ct " ", h]
    | false, none => authTxt
    | true, some h => h
    | true, none => CleanText.empty
  let titleTxt := quoteWithComma (renderTitleCaseChicago r.titlePreserveCase r.title)
  let s0 : List ChicagoSegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendCommaSegs s0 [.plain titleTxt]
  let platOpt := r.platform <|> siteNameOf r
  let s2 := addCommaPlain s1 platOpt
  let s3 := addCommaPlain s2 (r.medium <|> r.genre)
  let s4 := match r.date with
    | .noDate => s3
    | ds => addCommaPlain s3 (some (formatFullDateStatusChicago ds none))
  let s5 := appendPinpointNote s4 pinpoint r.locator
  ensureTerminalPeriod (appendOnlineTailNote s5 r)

def formatBibEntrySocial (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) : List ChicagoSegment :=
  let effSuf := effectiveSuffix sys suffix
  let authTxt := formatBibAuthors r.hasEtAl r.creators
  let handleOpt := formatHandleSuffix r.handle
  let leadTxt := match authTxt.isEmpty, handleOpt with
    | false, some h => concatCleanLinear [authTxt, ct " ", h]
    | false, none => authTxt
    | true, some h => h
    | true, none => CleanText.empty
  let titleTxt := quoteWithPeriod (renderTitleCaseChicago r.titlePreserveCase r.title)
  let yearTxt := formatYearStatusChicago r.date effSuf
  let s0 : List ChicagoSegment :=
    if !leadTxt.isEmpty then
      let head := formatBibOrAdHead sys leadTxt yearTxt
      if titleTxt.isEmpty then head else appendPeriodSegs head [.plain titleTxt]
    else if titleTxt.isEmpty then []
    else match sys with
      | .notesBib => [.plain titleTxt]
      | .authorDate => appendPeriodSegs [.plain titleTxt] [.plain yearTxt]
  let platOpt := r.platform <|> siteNameOf r
  let s1 := addPeriodPlain s0 platOpt
  let s2 := addCommaPlain s1 (r.medium <|> r.genre)
  let s3 := match sys with
    | .notesBib =>
      match r.date with
      | .noDate => s2
      | ds => addCommaPlain s2 (some (formatFullDateStatusChicago ds none))
    | .authorDate => addCommaPlain s2 (formatMonthDayOfStatus? r.date)
  ensureTerminalPeriod (appendOnlineTailBib s3 r)

def diagnoseWebSocial (r : Chicago18Record) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.chicagoSection != .ch14_social then
      [missingDiag "MISSING_TITLE" "Web or blog record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online web or social record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

end CampCite.Chicago18.Sections.Ch14_WebSocial
