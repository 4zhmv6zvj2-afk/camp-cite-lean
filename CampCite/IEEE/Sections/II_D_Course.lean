import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_D_Course

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def formatSemesterParen (r : IEEERecord) : CleanText :=
  match r.semester with
  | some sem =>
    let semClean := stripStrayTrailingPeriod sem
    if semClean.isEmpty then formatDateInParensIEEE r.date r.pubStatus
    else if containsFourDigitYear semClean then
      concatCleanLinear [ct "(", semClean, ct ")"]
    else
      match r.date with
      | .published d =>
        concatCleanLinear [ct "(", CleanText.ofNat d.year, ct ", ", semClean, ct ")"]
      | _ => concatCleanLinear [ct "(", semClean, ct ")"]
  | none => formatDateInParensIEEE r.date r.pubStatus

private def formatCourseLabel (codeOpt : Option CleanText) (titleTxt : CleanText) : CleanText :=
  match codeOpt with
  | some code =>
    let c := stripStrayTrailingPeriod code
    if c.isEmpty then titleTxt
    else if titleTxt.isEmpty then c
    else concatCleanLinear [c, ct ": ", titleTxt]
  | none => titleTxt

def formatCourse (r : IEEERecord) : List IEEESegment :=
  let leadTxt :=
    match r.institution with
    | some inst => inst
    | none =>
      let auth := joinContributorsIEEE r.hasEtAl r.creators
      if !auth.isEmpty then auth
      else match r.publisher with
        | some pub => pub
        | none => CleanText.empty
  let s0 : List IEEESegment := if leadTxt.isEmpty then [] else [.plain leadTxt]
  let s1 := appendPeriodSegs s0 [.plain (formatDateInParensIEEE r.date r.pubStatus)]
  let titleTxt := formatCourseLabel r.courseCode (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s2 := if titleTxt.isEmpty then s1 else appendPeriodSegs s1 [.plain titleTxt]
  SecIII_Online.appendOnlineTail s2 r

def formatCoursepack (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let packTitle := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s1 := if packTitle.isEmpty then s0 else appendPeriodSegs s0 [.plain packTitle]
  let s2 := appendPeriodSegs s1 [.plain (formatSemesterParen r)]
  let courseCont := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let courseLabel := formatCourseLabel r.courseCode courseCont
  let s3 := if courseLabel.isEmpty then s2 else appendPeriodSegs s2 [.plain courseLabel]
  let pubOpt := match r.publisher with
    | some p => some p
    | none => r.institution
  let s4 := match formatPlacePublisher r.publisherPlace pubOpt r.originalLanguage with
    | some pp => appendPeriodSegs s3 [.plain pp]
    | none => s3
  SecIII_Online.appendOnlineTail s4 r

def diagnoseCourse (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.courseCode.isNone then
      [missingDiag "MISSING_TITLE" "Course record requires a non-empty course title or code." r.id]
    else []
  let instDiag :=
    if r.institution.isNone && r.creators.isEmpty && r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION" "Course record is missing a university or institution name." r.id .warning]
    else []
  titleDiag ++ instDiag

def diagnoseCoursepack (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Coursepack record requires a non-empty coursepack title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.institution.isNone then
      [missingDiag "MISSING_PUBLISHER" "Coursepack record is missing a university or publisher name." r.id .warning]
    else []
  titleDiag ++ pubDiag

end CampCite.IEEE.Sections.II_D_Course
