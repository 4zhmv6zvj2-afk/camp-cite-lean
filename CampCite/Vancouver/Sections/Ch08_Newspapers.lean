import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch08_Newspapers

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatNewspaper (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod auth title
  let paperBase := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let paper := match r.edition with
    | some ed =>
      let edClean := stripStrayTrailingPeriod ed
      if edClean.isEmpty || paperBase.isEmpty then paperBase
      else concatCleanLinear [paperBase, ct " (", edClean, ct ")"]
    | none => paperBase
  let s1 := appendPeriod s0 paper
  let dateTxt := formatDateStatusVancouver r.date
  let dateFull := match formatCitedBracketVancouver r.updatedDate r.accessedDate with
    | some br => appendSpace dateTxt br
    | none => dateTxt
  let locPart := match r.sectionColumn, formatOptBarePagesVancouver r.locator with
    | some sc, some p => concatCleanLinear [stripStrayTrailingPeriod sc, ct ":", p]
    | some sc, none => stripStrayTrailingPeriod sc
    | none, some p => p
    | none, none => CleanText.empty
  let dateLoc := if locPart.isEmpty then dateFull else concatCleanLinear [dateFull, ct ";", locPart]
  let s2 := appendPeriod s1 dateLoc
  appendIdentifiersTail s2 r

def diagnoseNewspaper (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Newspaper record requires a non-empty article title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Newspaper record requires a newspaper name." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Vancouver.Sections.Ch08_Newspapers
