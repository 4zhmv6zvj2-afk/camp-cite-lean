import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_J_News

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatNews (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let s1 :=
    match r.containerTitle with
    | some c =>
      let srcTxt := stripTrailingCommasClean c.text
      if srcTxt.isEmpty then s0
      else appendCommaSegs s0 [.italic srcTxt]
    | none => s0
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s2 :=
    if isNoDate then appendPeriodSegs s1 [.plain dateTxt]
    else addCommaPlain s1 (some dateTxt)
  let s3 := addCommaPlain s2 (formatOptIEEELocator r.locator)
  SecIII_Online.appendOnlineTail s3 r

def diagnoseNews (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "News article record requires a non-empty article title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "News article record requires a non-empty news source title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.IEEE.Sections.II_J_News
