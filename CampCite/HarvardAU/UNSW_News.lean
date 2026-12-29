import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_News

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatNewspaper (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let paperOpt := r.containerTitle.bind fun c =>
    let pt := renderContainerTitleMaximal r.containerPreserveCase c
    if pt.isEmpty then none else some pt
  let s3 :=
    if !hasCreators && paperOpt.isSome then
      let s1 :=
        if title.isEmpty then head
        else
          let base := appendSpaceSegs head [.plain (CleanText.concat [ct "'", title, ct "'"])]
          match translatedTitleOpt r with
          | some tt => appendSpaceSegs base [.plain tt]
          | none => base
      let s2 := addCommaItalic s1 paperOpt
      let dateTail := match formatDayMonthFromDateStatus r.date with
        | some dm => CleanText.concat [dm, ct " ", yearDisp]
        | none => yearDisp
      addCommaPlain s2 (some dateTail)
    else
      let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
      let s2 := addCommaItalic s1 paperOpt
      addCommaPlain s2 (formatDayMonthFromDateStatus r.date)
  let s4 := addCommaPlain s3 (formatOptLocatorUNSW r.locator)
  let archOpt := r.archive.bind fun a =>
    let t := stripStrayTrailingPeriod a
    if t.isEmpty then none else some t
  let accessedOpt := r.accessedDate.bind fun d =>
    if d.isValid then some (formatAccessedDateAU d) else none
  match archOpt with
  | some arch =>
    if r.doi.isNone && r.url.isNone then
      let s5 := match accessedOpt with
        | some acc => addCommaPlain s4 (some (CleanText.concat [ct "accessed ", acc, ct " from ", arch]))
        | none => addCommaPlain s4 (some arch)
      ensureTerminalPeriod s5
    else finishEntry s4 r
  | none => finishEntry s4 r

def diagnoseNewspaper (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required news article title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_News
