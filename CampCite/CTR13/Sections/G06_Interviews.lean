import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G06

private def interviewDayMonth (r : CTRRecord) : Option CleanText :=
  match r.eventDate with
  | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
  | none => dateStatusDayMonth r.date

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let hasTitleOrRecip := !title.isEmpty || r.recipient.isSome
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      if title.isEmpty then [.plain (CleanText.append yr (ct " "))]
      else [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct ". "])]
    else if title.isEmpty then
      formatRefCreators listAll r.creators ++ [.plain (CleanText.concat [ct " ", yr, ct " "])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'. "])]
  let withRecip : List RefSegment := match r.recipient with
    | none => []
    | some nm =>
      if nm.isEmpty then []
      else [.plain (CleanText.concat [ct "Interview with ", nm, ct ". "])]
  let verb : CleanText :=
    if hasTitleOrRecip then ct "Interview by " else ct "Interviewed by "
  let byInterviewer : List RefSegment := match r.description with
    | none => []
    | some iv =>
      if iv.isEmpty then []
      else [.plain (CleanText.concat [verb, iv, ct " for "])]
  let containerSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some c => [.italic c.render]
  let locOpt := r.locator.map (fun l => l.renderInRef)
  lead ++ withRecip ++ byInterviewer ++ containerSeg ++
  commaTail [r.publisher, interviewDayMonth r, locOpt] ++
  availabilitySegments r.doi r.url r.accessedDate true

def requireAccessedForDoi : Bool := true

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missCreator :=
    if r.creators.isEmpty then
      [missingDiag "MISSING_INTERVIEWEE"
        "Interview (G6) should identify the interviewee." r.id .warning]
    else []
  let missContainer :=
    if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE"
        "Required publication or broadcast title is missing for interview (G6)." r.id]
    else []
  missCreator ++ missContainer

end G06

end CampCite.CTR13.Sections
