import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch04_Reports

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

private def formatReportNumber? (opt : Option CleanText) : Option CleanText :=
  opt.bind fun rn =>
    let clean := stripStrayTrailingPeriod rn
    if clean.isEmpty then none
    else
      let low := clean.chars.map Title.asciiToLower
      let hasLabel :=
        listHasPrefix low "report no.".toList ||
        listHasPrefix low "contract no.".toList ||
        listHasPrefix low "grant no.".toList ||
        listHasPrefix low "no.".toList
      if hasLabel then some clean
      else some (CleanText.append (ct "Report No.: ") clean)

def formatReport (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod auth title
  let s1 := appendPeriod s0 (formatPublicationBlock r none r.institution (r.accessedDate.isSome))
  let s2 := appendOptPeriod s1 (formatOptBookPagesVancouver r.locator)
  let s3 := appendOptPeriod s2 (formatReportNumber? r.reportNumber)
  let s4 := appendSeriesAndExtent s3 r
  appendIdentifiersTail s4 r

def diagnoseReport (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Report record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch04_Reports
