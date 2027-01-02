import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch14_Preprints

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatPreprint (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let preTag := r.medium <|> some (ct "Preprint")
  let title := formatTitleWithMedium r preTag
  let s0 := appendPeriod auth title
  let repoOpt := (r.repository <|> r.containerTitle.map ContainerTitle.text <|> r.institution)
    |>.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s1 := appendOptPeriod s0 repoOpt
  let dateTxt := formatDateStatusVancouver r.date
  let dateFull := match formatCitedBracketVancouver r.updatedDate r.accessedDate with
    | some br => appendSpace dateTxt br
    | none => dateTxt
  let s2 := appendPeriod s1 dateFull
  let s3 := appendSeriesAndExtent s2 r
  appendIdentifiersTail s3 r

def diagnosePreprint (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Preprint record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch14_Preprints
