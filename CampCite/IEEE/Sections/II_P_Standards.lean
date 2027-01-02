import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_P_Standards

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def resolveCorporateAuthor (r : IEEERecord) : Option CleanText :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  if !authTxt.isEmpty then some authTxt
  else
    (r.institution <|> r.publisher).map stripTrailingCommasClean
      |>.bind (fun t => if t.isEmpty then none else some t)

def formatStandard (r : IEEERecord) : List IEEESegment :=
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if titleTxt.isEmpty then [] else [.italic titleTxt]
  let stdOpt := r.standardNumber.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s1 := addCommaPlain s0 stdOpt
  let s2 := addCommaPlain s1 (resolveCorporateAuthor r)
  let placeOpt := r.publisherPlace.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s3 := addCommaPlain s2 placeOpt
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let omitNoDate := isNoDate && match stdOpt with
    | some s => containsFourDigitYear s
    | none => false
  let s4 :=
    if omitNoDate then s3
    else if isNoDate then appendPeriodSegs s3 [.plain dateTxt]
    else addCommaPlain s3 (some dateTxt)
  SecIII_Online.appendOnlineTail s4 r

def diagnoseStandard (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Standard record requires a non-empty title." r.id]
    else []
  let numDiag :=
    if r.standardNumber.isNone then
      [missingDiag "MISSING_STANDARD_NUMBER" "Standard record is missing a standard number." r.id .warning]
    else []
  titleDiag ++ numDiag

end CampCite.IEEE.Sections.II_P_Standards
