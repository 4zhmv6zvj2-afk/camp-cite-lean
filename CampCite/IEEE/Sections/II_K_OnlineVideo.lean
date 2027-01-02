import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_K_OnlineVideo

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatOnlineVideo (r : IEEERecord) : List IEEESegment :=
  let ownerTxt :=
    let auth := joinContributorsIEEE r.hasEtAl r.creators
    if !auth.isEmpty then auth
    else match r.publisher with
      | some p => p
      | none => match r.institution with
        | some i => i
        | none => CleanText.empty
  let s0 : List IEEESegment := if ownerTxt.isEmpty then [] else [.plain ownerTxt]
  let s1 := addCommaPlain s0 r.publisherPlace
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s2 := if titleTxt.isEmpty then s1 else appendPeriodSegs s1 [.italic titleTxt]
  let s3 := appendPeriodSegs s2 [.plain (formatDateInParensIEEE r.date r.pubStatus)]
  let med := match r.medium with
    | some m => m
    | none => ct "Online Video"
  SecIII_Online.appendOnlineTailWithMedium s3 r med true

def diagnoseOnlineVideo (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Online video record requires a non-empty video title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online video record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

end CampCite.IEEE.Sections.II_K_OnlineVideo
