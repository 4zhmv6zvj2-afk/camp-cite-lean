import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_E_Datasets

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def formatDatasetTitle (r : IEEERecord) : CleanText :=
  let base := renderTitleCaseIEEE r.titlePreserveCase r.title
  let withVer := match r.version with
    | some v =>
      let vClean := stripTrailingCommasClean v
      if base.isEmpty then vClean
      else if vClean.isEmpty then base
      else concatCleanLinear [base, ct ", ", vClean]
    | none => base
  quoteWithComma withVer

private def formatDistributor? (repoOpt : Option CleanText) : Option CleanText :=
  repoOpt.bind fun repo =>
    let rClean := stripTrailingCommasClean repo
    if rClean.isEmpty then none
    else
      let low := rClean.chars.map Title.asciiToLower
      if listHasPrefix low "distributed by ".toList then some rClean
      else some (CleanText.append (ct "distributed by ") rClean)

def formatDataset (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let (dateTxt, _) := formatDateStatusIEEE r.date r.pubStatus
  let s1 := addCommaPlain s0 (some dateTxt)
  let titleTxt := formatDatasetTitle r
  let s2 := if titleTxt.isEmpty then s1 else appendCommaSegs s1 [.plain titleTxt]
  let srcOpt := match r.publisher with
    | some p => some p
    | none => r.institution
  let s3 := addCommaPlain s2 srcOpt
  let s4 := addCommaPlain s3 (formatDistributor? r.repository)
  SecIII_Online.appendOnlineTail s4 r

def diagnoseDataset (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Dataset record requires a non-empty dataset title." r.id]
    else []
  let idDiag :=
    if r.doi.isNone && r.url.isNone then
      [missingDiag "MISSING_IDENTIFIER" "Dataset record is missing a DOI or URL." r.id .warning]
    else []
  titleDiag ++ idDiag

end CampCite.IEEE.Sections.II_E_Datasets
