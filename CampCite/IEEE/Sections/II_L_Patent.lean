import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_L_Patent

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def containsWordPatent (cs : List Char) : Bool :=
  let rec go : List Char → Bool
    | [] => false
    | l@(_ :: rest) =>
      if listHasPrefix l "patent".toList then true
      else go rest
  go (cs.map Title.asciiToLower)

private def formatPatentNumber? (r : IEEERecord) : Option CleanText :=
  r.patentNumber.bind fun pn =>
    let clean := stripTrailingCommasClean pn
    if clean.isEmpty then none
    else if containsWordPatent clean.chars then some clean
    else match r.jurisdiction with
      | some j =>
        let jClean := stripTrailingCommasClean j
        if jClean.isEmpty then some (CleanText.append (ct "Patent ") clean)
        else some (concatCleanLinear [jClean, ct " Patent ", clean])
      | none => some (CleanText.append (ct "Patent ") clean)

private def formatPartialDateYearFirstIEEE (d : PartialDate) : CleanText :=
  let yr := CleanText.ofNat d.year
  let base := match d.month with
    | none => yr
    | some m =>
      let mn := monthAbbrevIEEE m
      if mn.isEmpty then yr
      else match d.day with
        | some day =>
          if 1 <= day && day <= 31 then
            concatCleanLinear [yr, ct ", ", mn, ct " ", CleanText.ofNat day]
          else concatCleanLinear [yr, ct ", ", mn]
        | none => concatCleanLinear [yr, ct ", ", mn]
  if d.circa then CleanText.append (ct "ca. ") base else base

private def formatDateYearFirstInParensIEEE (ds : DateStatus) (pubStatus : Option IEEEPubStatus) :
    CleanText :=
  match pubStatus, ds with
  | none, .published d =>
    concatCleanLinear [ct "(", formatPartialDateYearFirstIEEE d, ct ")"]
  | _, _ => formatDateInParensIEEE ds pubStatus

def formatPatent (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let s1 := match r.originalLanguage with
    | some lang => appendSpaceSegs s0 [.plain (concatCleanLinear [ct "(in ", lang, ct "),"])]
    | none => s0
  let s2 := match formatPatentNumber? r with
    | some pn => appendCommaSegs s1 [.plain pn]
    | none => s1
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s3 :=
    if isNoDate then appendPeriodSegs s2 [.plain dateTxt]
    else addCommaPlain s2 (some dateTxt)
  SecIII_Online.appendOnlineTail s3 r

def formatPatentOnline (r : IEEERecord) : List IEEESegment :=
  let titleTxt := renderTitleSentenceIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if titleTxt.isEmpty then [] else [.plain titleTxt]
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let s1 :=
    if authTxt.isEmpty then s0
    else addCommaPlain s0 (some (CleanText.append (ct "by ") authTxt))
  let s2 := appendPeriodSegs s1 [.plain (formatDateYearFirstInParensIEEE r.date r.pubStatus)]
  let s3 := match formatPatentNumber? r with
    | some pn => appendPeriodSegs s2 [.plain pn]
    | none => s2
  let med := match r.medium with
    | some m => m
    | none => ct "Online"
  SecIII_Online.appendOnlineTailWithMedium s3 r med false

def diagnosePatent (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Patent record requires a non-empty patent title." r.id]
    else []
  let numDiag :=
    if r.patentNumber.isNone then
      [missingDiag "MISSING_PATENT_NUMBER" "Patent record requires a non-empty patent number." r.id]
    else []
  titleDiag ++ numDiag

def diagnosePatentOnline (r : IEEERecord) : List Diagnostic :=
  let base := diagnosePatent r
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online patent record is missing a URL." r.id .warning]
    else []
  base ++ urlDiag

end CampCite.IEEE.Sections.II_L_Patent
