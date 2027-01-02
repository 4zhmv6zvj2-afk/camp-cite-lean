import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_I_Manuals

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatManualPrint (r : IEEERecord) : List IEEESegment :=
  SecIII_Online.appendOnlineTail (formatManualOrHandbookPrint r r.version) r

def formatManualOnline (r : IEEERecord) : List IEEESegment :=
  let authBase := joinContributorsIEEE r.hasEtAl r.creators
  let s0 : List IEEESegment :=
    if !authBase.isEmpty then
      if isSingleOrgCreator r.creators && r.publisher.isNone then
        addCommaPlain [.plain authBase] r.publisherPlace
      else [.plain authBase]
    else
      let coOpt := match r.publisher with
        | some p => some p
        | none => r.institution
      match coOpt with
      | some co => addCommaPlain [.plain co] r.publisherPlace
      | none =>
        match r.publisherPlace with
        | some pl => [.plain pl]
        | none => []
  let titleBase := renderTitleCaseIEEE r.titlePreserveCase r.title
  let titleTxt := match r.version with
    | some v =>
      let vClean := stripStrayTrailingPeriod v
      if titleBase.isEmpty then vClean
      else if vClean.isEmpty then titleBase
      else concatCleanLinear [titleBase, ct " ", vClean]
    | none => titleBase
  let s1 := if titleTxt.isEmpty then s0 else appendPeriodSegs s0 [.italic titleTxt]
  let s2 := addCommaPlain s1 (r.edition.bind formatEditionIEEE?)
  let s3 := appendPeriodSegs s2 [.plain (formatDateInParensIEEE r.date r.pubStatus)]
  SecIII_Online.appendOnlineTail s3 r

def diagnoseManualPrint (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Print manual record requires a non-empty manual title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.institution.isNone then
      [missingDiag "MISSING_PUBLISHER" "Print manual record is missing a company or publisher name." r.id .warning]
    else []
  titleDiag ++ pubDiag

def diagnoseManualOnline (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Online manual record requires a non-empty manual title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online manual record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

end CampCite.IEEE.Sections.II_I_Manuals
