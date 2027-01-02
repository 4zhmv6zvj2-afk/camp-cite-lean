import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_F_Handbooks

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatHandbook (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.italic titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (CleanText.append authTxt (ct ", ")), .italic titleTxt]
  let s1 := addCommaPlain s0 (r.edition.bind formatEditionIEEE?)
  let pubOpt := match r.publisher with
    | some p => some p
    | none => r.institution
  let s2 := addCommaPlain s1 pubOpt
  let s3 := addCommaPlain s2 r.publisherPlace
  let s4 := addCommaPlain s3 r.series
  let s5 := addCommaPlain s4 r.reportNumber
  let s6 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s5 (some (CleanText.append (ct "vol. ") v))
    | none => s5
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s7 :=
    if isNoDate then appendPeriodSegs s6 [.plain dateTxt]
    else addCommaPlain s6 (some dateTxt)
  let s8 := addCommaPlain s7 (formatOptIEEELocator r.locator)
  SecIII_Online.appendOnlineTail s8 r

def diagnoseHandbook (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Handbook record requires a non-empty handbook title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.institution.isNone then
      [missingDiag "MISSING_PUBLISHER" "Handbook record is missing a company or publisher name." r.id .warning]
    else []
  titleDiag ++ pubDiag

end CampCite.IEEE.Sections.II_F_Handbooks
