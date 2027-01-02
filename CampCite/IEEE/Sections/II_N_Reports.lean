import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_N_Reports

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def quoteWithPeriod (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then
    concatCleanLinear [ct "\"", body, ct "\""]
  else
    concatCleanLinear [ct "\"", body, ct ".\""]

private def hasReportLabelPrefix (t : CleanText) : Bool :=
  let low := (Title.trimCollapseClean t).chars.map Title.asciiToLower
  let prefixes : List (List Char) :=
    ["rep.", "rep ", "report ", "tech. rep", "tech. memo", "sci. rep",
     "memo.", "final rep", "contract ", "no.", "white paper", "paper "].map String.toList
  prefixes.any (listHasPrefix low)

private def formatReportDesignator (r : IEEERecord) : List CleanText :=
  match r.reportNumber.map stripTrailingCommasClean, r.genre.map stripTrailingCommasClean with
  | some rn, some g =>
    if rn.isEmpty then if g.isEmpty then [] else [g]
    else if g.isEmpty then
      if hasReportLabelPrefix rn then [rn] else [CleanText.append (ct "Rep. ") rn]
    else if hasReportLabelPrefix rn then [rn, g]
    else [concatCleanLinear [g, ct " ", rn]]
  | some rn, none =>
    if rn.isEmpty then []
    else if hasReportLabelPrefix rn then [rn]
    else [CleanText.append (ct "Rep. ") rn]
  | none, some g =>
    if g.isEmpty then [] else [g]
  | none, none => []

private def resolveCompanyParts (r : IEEERecord) : List CleanText :=
  let dept := r.department.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let inst := r.institution.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let pub := r.publisher.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let pubDedup := match inst, pub with
    | some i, some p => if i == p then none else some p
    | _, p => p
  let place := r.publisherPlace.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  ([dept, inst, pubDedup, place]).filterMap id

def formatReport (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let contOpt := r.containerTitle.bind fun c =>
    let q := quoteWithComma c.text
    if q.isEmpty then none else some (CleanText.append (ct "in ") q)
  let companyParts := resolveCompanyParts r
  let desigParts := formatReportDesignator r
  let verOpt := r.version.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let volOpt := r.volume.bind cleanVolumeNum? |>.map (CleanText.append (ct "vol. "))
  let issOpt := r.issue.bind cleanIssueNum? |>.map (CleanText.append (ct "no. "))
  let locOpt := formatOptIEEELocator r.locator
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let omitNoDate := isNoDate && r.accessedDate.isSome
  let hasMiddle :=
    contOpt.isSome || !companyParts.isEmpty || !desigParts.isEmpty ||
    verOpt.isSome || volOpt.isSome || issOpt.isSome || locOpt.isSome || !isNoDate
  let rawTitle := renderTitleSentenceIEEE r.titlePreserveCase r.title
  let titleTxt := if hasMiddle then quoteWithComma rawTitle else quoteWithPeriod rawTitle
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let s1 := match contOpt with
    | some c => appendSpaceSegs s0 [.plain c]
    | none => s0
  let s2 := companyParts.foldl (fun acc p => addCommaPlain acc (some p)) s1
  let s3 := desigParts.foldl (fun acc p => addCommaPlain acc (some p)) s2
  let s4 := addCommaPlain s3 verOpt
  let s5 :=
    if omitNoDate then s4
    else if isNoDate then appendPeriodSegs s4 [.plain dateTxt]
    else addCommaPlain s4 (some dateTxt)
  let s6 := addCommaPlain s5 volOpt
  let s7 := addCommaPlain s6 issOpt
  let s8 := addCommaPlain s7 locOpt
  SecIII_Online.appendOnlineTail s8 r

def diagnoseReport (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Report record requires a non-empty title." r.id]
  else []

end CampCite.IEEE.Sections.II_N_Reports
