import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_G_Lectures

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatLectureNotes (r : IEEERecord) : List IEEESegment :=
  let authTxt :=
    let auth := joinContributorsIEEE r.hasEtAl r.creators
    if !auth.isEmpty then auth
    else match r.institution with
      | some inst => inst
      | none => CleanText.empty
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := appendPeriodSegs s0 [.plain (formatDateInParensIEEE r.date r.pubStatus)]
  let titleTxt := renderTitleSentenceIEEE r.titlePreserveCase r.title
  let s2 := if titleTxt.isEmpty then s1 else appendPeriodSegs s1 [.plain titleTxt]
  if r.url.isSome then
    let med := match r.medium with
      | some m => m
      | none => ct "Online"
    SecIII_Online.appendOnlineTailWithMedium s2 r med false
  else
    let s3 := match r.medium with
      | some m => appendSpaceSegs s2 [.plain (SecIII_Online.bracketMedium m)]
      | none => s2
    SecIII_Online.appendOnlineTail s3 r

def formatLectureOnline (r : IEEERecord) : List IEEESegment :=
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
  let titleTxt := renderTitleSentenceIEEE r.titlePreserveCase r.title
  let s2 := if titleTxt.isEmpty then s1 else appendPeriodSegs s1 [.plain titleTxt]
  let med := match r.medium with
    | some m => m
    | none => ct "Online"
  SecIII_Online.appendOnlineTailWithMedium s2 r med true

def diagnoseLectureNotes (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Lecture notes record requires a non-empty lecture title." r.id]
  else []

def diagnoseLectureOnline (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Online lecture record requires a non-empty lecture title." r.id]
    else []
  let instDiag :=
    if r.institution.isNone && r.creators.isEmpty && r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION" "Online lecture record is missing a university or institution name." r.id .warning]
    else []
  titleDiag ++ instDiag

end CampCite.IEEE.Sections.II_G_Lectures
