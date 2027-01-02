import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch09_Maps

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatMap (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let mapTag := r.medium <|> some (ct "map")
  let title := formatTitleWithMedium r mapTag
  let s0 := appendPeriod auth title
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendPeriod s1 (formatPublicationBlock r none r.institution (r.accessedDate.isSome))
  let physOpt := match r.extent.map stripStrayTrailingPeriod, r.scale.map stripStrayTrailingPeriod with
    | some e, some sc => some (appendSemicolon e sc)
    | some e, none => some e
    | none, some sc => some sc
    | none, none => none
  let s3 := appendOptPeriod s2 physOpt
  appendIdentifiersTail s3 r

def diagnoseMap (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Map record requires a non-empty title." r.id]
  else []

end CampCite.Vancouver.Sections.Ch09_Maps
