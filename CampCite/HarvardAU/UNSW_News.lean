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
  let s1 := appendTitleAndYear head r title yearDisp true false true
  let paperOpt := r.containerTitle.bind fun c =>
    let pt := renderContainerTitleMaximal r.containerPreserveCase c
    if pt.isEmpty then none else some pt
  let s2 := addCommaItalic s1 paperOpt
  let dateOpt :=
    if hasCreators then formatDayMonthFromDateStatus r.date
    else match formatDayMonthFromDateStatus r.date with
      | some dm => some (CleanText.concat [dm, ct " ", yearDisp])
      | none => some yearDisp
  let s3 := addCommaPlain s2 dateOpt
  let s4 := addCommaPlain s3 (formatOptLocatorUNSW r.locator)
  ensureTerminalPeriod (appendArchiveOrOnlineTail s4 r)

def diagnoseNewspaper (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required news article title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_News
