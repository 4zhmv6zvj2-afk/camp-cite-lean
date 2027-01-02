import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_H_Legal

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def isSupremeCourtReporter (rep : CleanText) : Bool :=
  let low := (stripTrailingCommasClean rep).chars.map Title.asciiToLower
  low == "u.s. reports".toList ||
  low == "united states reports".toList ||
  low == "u.s.".toList

private def isSupremeCourtName (c : CleanText) : Bool :=
  let low := (stripTrailingCommasClean c).chars.map Title.asciiToLower
  low == "u.s. supreme court".toList ||
  low == "supreme court of the united states".toList

private def isRomanStatuteCode (c : CleanText) : Bool :=
  let low := (stripTrailingCommasClean c).chars.map Title.asciiToLower
  low == "u.s. code".toList ||
  low == "us code".toList ||
  low == "u.s.c.".toList

private def formatParenNote (courtOpt noteOpt : Option CleanText) : Option CleanText :=
  match courtOpt, noteOpt with
  | some c, some n => some (concatCleanLinear [ct "(", c, ct "; ", n, ct ")"])
  | some c, none => some (concatCleanLinear [ct "(", c, ct ")"])
  | none, some n => some (concatCleanLinear [ct "(", n, ct ")"])
  | none, none => none

private def formatLawSection? (secOpt : Option CleanText) : Option CleanText :=
  secOpt.bind fun s =>
    let clean := stripTrailingCommasClean s
    if clean.isEmpty then none
    else
      let low := clean.chars.map Title.asciiToLower
      if listHasPrefix low "section".toList || clean.chars.head? == some '§' then
        some clean
      else if clean.chars.contains '–' then
        some (CleanText.append (ct "sections ") clean)
      else
        some (CleanText.append (ct "section ") clean)

def formatCase (r : IEEERecord) : List IEEESegment :=
  let titleTxt := renderCaseTitleIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if titleTxt.isEmpty then [] else [.plain titleTxt]
  let s1 :=
    match r.containerTitle with
    | some c =>
      let rep := stripTrailingCommasClean c.text
      if rep.isEmpty then s0
      else
        let isLowerCourt := match r.court with
          | some ctName => !isSupremeCourtName ctName
          | none => !isSupremeCourtReporter rep
        if isLowerCourt then appendCommaSegs s0 [.italic rep]
        else addCommaPlain s0 (some rep)
    | none => s0
  let s2 := addCommaPlain s1 r.series
  let s3 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s2 (some (CleanText.append (ct "vol. ") v))
    | none => s2
  let s4 := addCommaPlain s3 r.legalCitation
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s5 :=
    if isNoDate then appendPeriodSegs s4 [.plain dateTxt]
    else addCommaPlain s4 (some dateTxt)
  let s6 := addCommaPlain s5 (formatOptIEEELocator r.locator)
  let s7 := match formatParenNote r.court r.note with
    | some pn => appendSpaceSegs s6 [.plain pn]
    | none => s6
  SecIII_Online.appendOnlineTail s7 r

def formatLaw (r : IEEERecord) : List IEEESegment :=
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if titleTxt.isEmpty then [] else [.plain titleTxt]
  let s1 := addCommaPlain s0 r.legalCitation
  let s2 := addCommaPlain s1 (formatLawSection? r.sectionNumber)
  let s3 :=
    match r.containerTitle with
    | some c =>
      let ctTxt := stripTrailingCommasClean c.text
      if ctTxt.isEmpty then s2
      else if isRomanStatuteCode ctTxt then addCommaPlain s2 (some ctTxt)
      else appendCommaSegs s2 [.italic ctTxt]
    | none => s2
  let s4 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s3 (some (CleanText.append (ct "vol. ") v))
    | none => s3
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s5 :=
    if isNoDate then
      if containsFourDigitYear titleTxt then s4
      else appendPeriodSegs s4 [.plain dateTxt]
    else addCommaPlain s4 (some dateTxt)
  let s6 := addCommaPlain s5 (formatOptIEEELocator r.locator)
  let s7 := match r.note with
    | some n => appendSpaceSegs s6 [.plain (concatCleanLinear [ct "(", n, ct ")"])]
    | none => s6
  SecIII_Online.appendOnlineTail s7 r

def diagnoseCase (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Legal case record requires a non-empty case name." r.id]
  else []

def diagnoseLaw (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty && r.legalCitation.isNone && Core.FormatNormalize.isMissingContainer r.containerTitle then
    [missingDiag "MISSING_TITLE" "Legal statute record requires a title, code, or legal citation." r.id]
  else []

end CampCite.IEEE.Sections.II_H_Legal
