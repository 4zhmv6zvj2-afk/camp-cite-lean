import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_Q_Theses

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def hasThesisReportPrefix (t : CleanText) : Bool :=
  let low := (Title.trimCollapseClean t).chars.map Title.asciiToLower
  let prefixes : List (List Char) :=
    ["rep.", "rep ", "tech. rep", "report ", "no."].map String.toList
  prefixes.any (listHasPrefix low)

private def formatThesisReportNo (opt : Option CleanText) : Option CleanText :=
  opt.bind fun rn =>
    let rn' := stripTrailingCommasClean rn
    if rn'.isEmpty then none
    else if hasThesisReportPrefix rn' then some rn'
    else some (CleanText.append (ct "Rep. ") rn')

def formatThesis (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  -- Honor author-supplied degree wording (thesis vs. dissertation) verbatim per IEEE §II.Q Note.
  let genreOpt := r.genre.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s1 := addCommaPlain s0 genreOpt
  let deptOpt := r.department.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s2 := addCommaPlain s1 deptOpt
  let instOpt := (r.institution <|> r.publisher).map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s3 := addCommaPlain s2 instOpt
  let placeOpt := r.publisherPlace.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s4 := addCommaPlain s3 placeOpt
  let s5 := addCommaPlain s4 (formatThesisReportNo r.reportNumber)
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s6 :=
    if isNoDate then appendPeriodSegs s5 [.plain dateTxt]
    else addCommaPlain s5 (some dateTxt)
  SecIII_Online.appendOnlineTail s6 r

def diagnoseThesis (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Thesis or dissertation record requires a non-empty title." r.id]
    else []
  let instDiag :=
    if r.institution.isNone && r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION" "Thesis or dissertation record is missing an institution." r.id .warning]
    else []
  titleDiag ++ instDiag

end CampCite.IEEE.Sections.II_Q_Theses
