import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_A_Blogs

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatBlog (r : IEEERecord) : List IEEESegment :=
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
      let blogTxt := stripTrailingCommasClean c.text
      if blogTxt.isEmpty then s0
      else appendCommaSegs s0 [.italic blogTxt]
    | none => s0
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s2 :=
    if isNoDate then appendPeriodSegs s1 [.plain dateTxt]
    else addCommaPlain s1 (some dateTxt)
  SecIII_Online.appendOnlineTail s2 r

def diagnoseBlog (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Blog post record requires a non-empty post title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Blog post record requires a non-empty blog title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Blog post record is missing a URL." r.id .warning]
    else []
  titleDiag ++ contDiag ++ urlDiag

end CampCite.IEEE.Sections.II_A_Blogs
