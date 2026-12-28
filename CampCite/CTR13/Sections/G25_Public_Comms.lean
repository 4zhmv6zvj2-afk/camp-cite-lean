import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G25

private def emailClause (r : CTRRecord) (withPeriod : Bool) : List RefSegment :=
  match nonEmpty r.identifier with
  | some email =>
    let trail :=
      if withPeriod && !endsWithTerminalPunct email.chars then ct "." else ct ""
    [.plain (CleanText.concat [ct " Available email: ", email, trail])]
  | none =>
    availabilitySegments r.doi r.url r.accessedDate false

private def formatDiscussionMessage (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let contOpt := nonEmptyContainer r.containerTitle
  let dmOpt := dateStatusDayMonth r.date
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase
    (contOpt.isSome || dmOpt.isSome)
  let listSeg : List RefSegment := match contOpt with
    | some c => [.italic c.render]
    | none => []
  let dmSeg : List RefSegment := match dmOpt with
    | some dm =>
      let lead := if listSeg.isEmpty then ct "" else ct ", "
      [.plain (CleanText.concat [lead, dm, periodOrEmpty dm])]
    | none =>
      match contOpt with
      | some c => [.plain (periodOrEmpty c.render)]
      | none => []
  head ++ listSeg ++ dmSeg ++ emailClause r true

private def formatWholeDiscussionGroup (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let head : List RefSegment :=
    if title.isEmpty then [.plain (CleanText.append yr (ct "."))]
    else [.italic title, .plain (CleanText.concat [ct " ", yr, ct "."])]
  let accSeg : List RefSegment := match r.accessedDate with
    | some acc => [.accessed acc]
    | none => []
  match nonEmpty r.identifier with
  | some _ => head ++ emailClause r false ++ accSeg
  | none => head ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatLeaflet (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct "Leaflet"
  let obtained : Option CleanText := match nonEmpty r.eventDate with
    | some d => some d
    | none => r.accessedDate.map PartialDate.formatAccessed
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++ optPlainClause obtained

def format (listAll : Bool) (sub : G25Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g25_1 => formatDiscussionMessage listAll r suffix
  | .g25_2 => formatWholeDiscussionGroup r suffix
  | .g25_3 => formatLeaflet listAll r suffix
  | .g25_4 | .g25_5 => []

def requireAccessedForDoi : G25Sub → Bool
  | .g25_2 => true
  | _ => false

def diagnose (sub : G25Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g25_1 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required discussion message subject is missing." r.id]
      else []
    let missList :=
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE" "Required discussion group name is missing." r.id]
      else []
    let missEmail :=
      if isMissingText r.identifier && r.url.isNone then
        [missingDiag "MISSING_EMAIL"
          "Discussion list message (G25.1) should include an email address." r.id .warning]
      else []
    missTitle ++ missList ++ missEmail
  | .g25_2 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required discussion group name is missing." r.id]
      else []
    let missEmail :=
      if isMissingText r.identifier && r.url.isNone then
        [missingDiag "MISSING_EMAIL"
          "Discussion group (G25.2) should include an email address." r.id .warning]
      else []
    let missAcc :=
      if r.accessedDate.isNone && !(r.url.isSome || r.doi.isSome) then
        [missingDiag "MISSING_ACCESSED_DATE"
          "Entire discussion group (G25.2) should include an accessed date." r.id .warning]
      else []
    missTitle ++ missEmail ++ missAcc
  | .g25_3 =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required leaflet title is missing." r.id]
    else []
  | .g25_4 | .g25_5 => []

end G25

end CampCite.CTR13.Sections
