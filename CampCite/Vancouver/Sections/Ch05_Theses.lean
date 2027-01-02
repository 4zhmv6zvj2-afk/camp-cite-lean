import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch05_Theses

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatThesis (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let degTag := r.degreeType <|> r.medium <|> some (ct "dissertation")
  let title := formatTitleWithMedium r degTag
  let s0 := appendPeriod auth title
  let s1 := appendPeriod s0 (formatPublicationBlock r none r.institution (r.accessedDate.isSome))
  let s2 := appendSeriesAndExtent s1 r
  appendIdentifiersTail s2 r

def diagnoseThesis (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Thesis record requires a non-empty title." r.id]
    else []
  let instDiag :=
    if r.institution.isNone && r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION" "Thesis record requires a degree-granting institution." r.id .warning]
    else []
  titleDiag ++ instDiag

end CampCite.Vancouver.Sections.Ch05_Theses
