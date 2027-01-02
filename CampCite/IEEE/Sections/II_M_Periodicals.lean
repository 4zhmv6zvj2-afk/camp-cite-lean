import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_M_Periodicals

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def resolveArticleNumber (r : IEEERecord) : Option CleanText :=
  match r.articleNumber.bind cleanArticleNum? with
  | some a => some a
  | none =>
    match r.locator with
    | some (.articleNumber num) => cleanArticleNum? num
    | _ => none

private def resolvePageLocator (r : IEEERecord) : Option CleanText :=
  match r.locator with
  | some (.articleNumber _) => none
  | loc => formatOptIEEELocator loc

private def formatTranslNote (r : IEEERecord) : Option CleanText :=
  let trNames := joinContributorsIEEE false r.translators
  if trNames.isEmpty then none
  else
    match r.note with
    | some n => some (concatCleanLinear [ct "(Transl.: ", trNames, ct ", ", n, ct ")"])
    | none => some (concatCleanLinear [ct "(Transl.: ", trNames, ct ")"])

def formatPeriodical (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let s1 :=
    if r.translators.isEmpty then
      match r.originalLanguage with
      | some lang => appendSpaceSegs s0 [.plain (concatCleanLinear [ct "(in ", lang, ct "),"])]
      | none => s0
    else s0
  let s2 :=
    match r.containerTitle with
    | some c =>
      let ctTxt := stripTrailingCommasClean c.text
      if ctTxt.isEmpty then s1
      else appendSpaceSegs s1 [.italic ctTxt]
    | none => s1
  let s3 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s2 (some (CleanText.append (ct "vol. ") v))
    | none => s2
  let s4 := match r.issue.bind cleanIssueNum? with
    | some i => addCommaPlain s3 (some (CleanText.append (ct "no. ") i))
    | none => s3
  let s5 := match r.partLabel.bind cleanPartLabel? with
    | some p => addCommaPlain s4 (some (CleanText.append (ct "pt. ") p))
    | none => s4
  let artNumOpt := resolveArticleNumber r
  let s6 :=
    if artNumOpt.isNone then addCommaPlain s5 (resolvePageLocator r)
    else s5
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s7 :=
    if isNoDate then appendPeriodSegs s6 [.plain dateTxt]
    else addCommaPlain s6 (some dateTxt)
  let s8 := match artNumOpt with
    | some art => addCommaPlain s7 (some (CleanText.append (ct "Art. no. ") art))
    | none => s7
  let s9 := match formatTranslNote r with
    | some tn => appendSpaceSegs s8 [.plain tn]
    | none => s8
  SecIII_Online.appendOnlineTail s9 r

def diagnosePeriodical (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Periodical record requires a non-empty article title." r.id]
    else []
  let needsContainer :=
    r.pubStatus != some .submittedForPublication && r.pubStatus != some .unpublished
  let contDiag :=
    if needsContainer && Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Periodical record requires a non-empty periodical title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.IEEE.Sections.II_M_Periodicals
