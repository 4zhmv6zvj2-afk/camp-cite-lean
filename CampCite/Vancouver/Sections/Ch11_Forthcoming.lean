import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch11_Forthcoming

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatForthcoming (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod auth title
  let venue := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => (formatPlacePublisherVancouver r.publisherPlace (r.publisher <|> r.institution)).getD CleanText.empty
  let s1 := appendPeriod s0 venue
  let forthTxt := match r.date with
    | .published d | .advanceOnline d =>
      CleanText.append (ct "Forthcoming ") (formatPartialDateVancouver d)
    | .inPress | .forthcoming | .noDate => ct "Forthcoming"
  let s2 := appendPeriod s1 forthTxt
  appendIdentifiersTail s2 r

def diagnoseForthcoming (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Forthcoming record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch11_Forthcoming
