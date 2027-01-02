import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch18_ElectronicDisk

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatElectronicDisk (r : VancouverRecord) : CleanText :=
  let auth :=
    let a := joinContributorsVancouver r.hasEtAl r.creators
    if !a.isEmpty then a else (formatEditorsVancouver r.hasEtAl r.editors).getD CleanText.empty
  let diskTag := r.medium <|> some (ct "CD-ROM")
  let title := formatTitleWithMedium r diskTag
  let s0 := appendPeriod auth title
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendOptPeriod s1 (r.version.map stripStrayTrailingPeriod)
  let s3 := appendPeriod s2 (formatPublicationBlock r none r.institution false)
  let s4 := appendSeriesAndExtent s3 r
  appendIdentifiersTail s4 r

def diagnoseElectronicDisk (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Electronic disk record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch18_ElectronicDisk
