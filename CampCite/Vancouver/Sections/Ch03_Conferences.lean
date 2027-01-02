import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch03_Conferences

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

private def formatEventBlock (r : VancouverRecord) : Option CleanText :=
  let nameOpt := r.eventName.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let dateOpt := r.eventDate.bind fun d =>
    if d.isValid then some (formatPartialDateVancouver d) else none
  let locOpt := r.eventLocation.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let parts := ([nameOpt, dateOpt, locOpt]).filterMap id
  if parts.isEmpty then none
  else some (intercalateCleanLinear (ct "; ") parts)

def formatConferenceProceedings (r : VancouverRecord) : CleanText :=
  let lead :=
    match formatEditorsVancouver r.hasEtAl r.editors with
    | some ed => ed
    | none => joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod lead title
  let s1 := appendOptPeriod s0 (formatEventBlock r)
  let s2 := appendPeriod s1 (formatPublicationBlock r none r.institution false)
  let s3 := appendSeriesAndExtent s2 r
  appendIdentifiersTail s3 r

def formatConferencePaper (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let paperTitle := formatTitleWithMedium r none
  let s0 := appendPeriod auth paperTitle
  let edPart := formatEditorsVancouver false r.editors
  let procTitle := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let inHead := match edPart with
    | some ed => appendPeriod (CleanText.append (ct "In: ") ed) procTitle
    | none => if procTitle.isEmpty then CleanText.empty else CleanText.append (ct "In: ") procTitle
  let s1 := appendPeriod s0 inHead
  let s2 := appendOptPeriod s1 (formatEventBlock r)
  let s3 := appendPeriod s2 (formatPublicationBlock r none r.institution false)
  let s4 := appendOptPeriod s3 (formatOptBookPagesVancouver r.locator)
  appendIdentifiersTail s4 r

def diagnoseConferenceProceedings (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty && r.eventName.isNone then
    [missingDiag "MISSING_TITLE" "Conference proceedings record requires a title or conference name." r.id]
  else []

def diagnoseConferencePaper (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Conference paper record requires a non-empty paper title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle && r.eventName.isNone then
      [missingDiag "MISSING_CONTAINER_TITLE" "Conference paper record requires a proceedings title or event name." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Vancouver.Sections.Ch03_Conferences
