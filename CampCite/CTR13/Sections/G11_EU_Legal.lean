import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G11

private def seriesIssueText (ser : Option CleanText) (iss : Option CleanText) : Option CleanText :=
  match nonEmpty ser, nonEmpty iss with
  | some s, some i => some (CleanText.concat [s, ct " ", i])
  | some s, none => some s
  | none, some i => some i
  | none, none => none

private def formatOJTail (r : CTRRecord) : List RefSegment :=
  let ojSeg : List RefSegment := match r.containerTitle with
    | some c => [.plain (ct " "), .italic c.render]
    | none => []
  let serIss : List RefSegment := match seriesIssueText r.series r.issue with
    | some si => [.plain (CleanText.append (ct " ") si)]
    | none => []
  let datePart := match nonEmpty r.eventDate with
    | some d => some d
    | none => dateStatusDayMonth r.date
  ojSeg ++ serIss ++ commaTail [datePart, r.locator.map Locator.renderInRef]

def requireAccessedForDoi (_sub : G11Sub) : Bool := false

def format (_listAll : Bool) (sub : G11Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  match sub with
  | .g11_1 =>
    let head : List RefSegment :=
      if title.isEmpty then [.plain yr]
      else [.italic title, .plain (CleanText.concat [ct " ", yr])]
    head ++ formatOJTail r
  | .g11_2 =>
    let head : List RefSegment :=
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
    -- CTR 13th G11.2: Commission decisions cite as cases (`identifier` + italic database).
    let body : List RefSegment := match nonEmpty r.identifier with
      | some decType =>
        let db := match nonEmpty r.collectionName with
          | some s => some s
          | none => r.containerTitle.map ContainerTitle.render
        let dbSeg : List RefSegment := match db with
          | some d => [.plain (ct " "), .italic d, .plain (periodOrEmpty d)]
          | none => []
        [.plain (CleanText.concat [ct " ", decType, periodOrEmpty decType])] ++ dbSeg
      | none =>
        formatOJTail r
    head ++ body ++ availabilitySegments r.doi r.url r.accessedDate false
  | .g11_3 =>
    let head : List RefSegment :=
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
    let idClause := optPlainClause r.identifier
    let pubSeg : List RefSegment := match r.containerTitle with
      | some c => [.plain (ct " "), .italic c.render]
      | none => []
    let tail := commaTail [nonEmpty r.volume, nonEmpty r.issue, r.locator.map Locator.renderInRef]
    head ++ idClause ++ pubSeg ++ tail

def diagnose (sub : G11Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required EU legal title is missing." r.id]
    else []
  let missContainer :=
    match sub with
    | .g11_1 | .g11_3 =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_PUBLICATION_TITLE"
          "EU legislation or judgement requires a publication title." r.id]
      else []
    | .g11_2 =>
      if isMissingContainer r.containerTitle && isMissingText r.identifier then
        [missingDiag "MISSING_PUBLICATION_TITLE"
          "EU directive, regulation, or decision requires a journal or decision label." r.id .warning]
      else []
  missTitle ++ missContainer

end G11

end CampCite.CTR13.Sections
