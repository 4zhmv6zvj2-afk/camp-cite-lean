import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch12_MeetingPapers

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatMeetingPaper (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r none
  let s0 := appendPeriod auth title
  let kind := match r.medium with
    | some m =>
      let mc := stripStrayTrailingPeriod m
      if mc.isEmpty then ct "Paper" else mc
    | none => ct "Paper"
  let eventNameOpt := (r.eventName <|> r.containerTitle.map ContainerTitle.text)
    |>.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let dateOpt := match r.eventDate with
    | some d => if d.isValid then some (formatPartialDateVancouver d) else none
    | none => match r.date with
      | .noDate => none
      | ds => some (formatDateStatusVancouver ds)
  let locOpt := (r.eventLocation <|> r.publisherPlace).map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let eventParts := ([eventNameOpt, dateOpt, locOpt]).filterMap id
  let presTxt :=
    if eventParts.isEmpty then CleanText.append kind (ct " presented at meeting")
    else concatCleanLinear [kind, ct " presented at: ", intercalateCleanLinear (ct "; ") eventParts]
  let s1 := appendPeriod s0 presTxt
  appendIdentifiersTail s1 r

def diagnoseMeetingPaper (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Meeting paper record requires a non-empty title." r.id]
    else []
  let evDiag :=
    if r.eventName.isNone && Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_EVENT_NAME" "Meeting paper record requires a meeting or conference name." r.id .warning]
    else []
  titleDiag ++ evDiag

end CampCite.Vancouver.Sections.Ch12_MeetingPapers
