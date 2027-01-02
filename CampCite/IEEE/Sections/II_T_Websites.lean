import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_T_Websites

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

private def resolveSiteTitle (r : IEEERecord) : Option CleanText :=
  match r.containerTitle with
  | some c =>
    let t := stripStrayTrailingPeriod c.text
    if t.isEmpty then none else some t
  | none =>
    r.publisher.map stripStrayTrailingPeriod
      |>.bind (fun t => if t.isEmpty then none else some t)

private def appendOptionalPubDate (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  if isNoDate then segs
  else appendPeriodSegs segs [.plain dateTxt]

def formatWebsite (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithPeriod (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendPeriodSegs s0 [.plain titleTxt]
  let s2 := match resolveSiteTitle r with
    | some site => appendPeriodSegs s1 [.plain site]
    | none => s1
  let s3 := appendOptionalPubDate s2 r
  SecIII_Online.appendOnlineTail (ensureTerminalPeriod s3) r

def formatSocialMedia (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let postTxt := quoteWithPeriod (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if postTxt.isEmpty then [] else [.plain postTxt]
    else if postTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", postTxt])]
  let s1 := match resolveSiteTitle r with
    | some platform => appendPeriodSegs s0 [.plain platform]
    | none => s0
  let s2 := appendOptionalPubDate s1 r
  SecIII_Online.appendOnlineTail (ensureTerminalPeriod s2) r

def diagnoseWebsite (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Website record requires a non-empty page title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Website record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

def diagnoseSocialMedia (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Social media record requires non-empty post text." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Social media record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

end CampCite.IEEE.Sections.II_T_Websites
