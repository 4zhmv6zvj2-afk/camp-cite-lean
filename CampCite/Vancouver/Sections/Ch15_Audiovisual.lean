import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch15_Audiovisual

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatAudiovisual (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let avTag := r.medium <|> some (ct "videocassette")
  let title := formatTitleWithMedium r avTag
  let s0 := appendPeriod auth title
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendPeriod s1 (formatPublicationBlock r none r.institution (r.accessedDate.isSome))
  let s3 := appendSeriesAndExtent s2 r
  appendIdentifiersTail s3 r

def diagnoseAudiovisual (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Audiovisual record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch15_Audiovisual
