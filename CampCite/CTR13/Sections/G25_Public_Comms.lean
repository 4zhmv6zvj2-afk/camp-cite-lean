import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G25

private def emailClause (r : CTRRecord) (withPeriod : Bool) : List RefSegment :=
  match r.identifier with
  | some email =>
    if email.isEmpty then []
    else
      let trail :=
        if withPeriod && !endsWithDotChars email.chars then ct "." else ct ""
      [.plain (CleanText.concat [ct " Available email: ", email, trail])]
  | none =>
    availabilitySegments r.doi r.url r.accessedDate false

private def formatDiscussionMessage (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := articleHead listAll r suffix r.title.renderSentenceCase
  let listSeg : List RefSegment := match r.containerTitle with
    | some c => [.italic c.render]
    | none => []
  let dmSeg : List RefSegment := match dateStatusDayMonth r.date with
    | some dm => [.plain (CleanText.concat [ct ", ", dm, ct "."])]
    | none => [.plain (ct ".")]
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
  match r.identifier with
  | some email =>
    if email.isEmpty then head ++ availabilitySegments r.doi r.url r.accessedDate true
    else head ++ emailClause r false ++ accSeg
  | none =>
    head ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatLeaflet (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match r.formatTag, r.medium with
    | some t, _ => if t.isEmpty then ct "Leaflet" else t
    | none, some m => if m.isEmpty then ct "Leaflet" else m
    | none, none => ct "Leaflet"
  let obtained : Option CleanText := match r.eventDate with
    | some d => if d.isEmpty then r.accessedDate.map PartialDate.formatAccessed else some d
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
      if r.containerTitle.isNone then
        [missingDiag "MISSING_CONTAINER_TITLE" "Required discussion group name is missing." r.id]
      else []
    let missEmail :=
      if r.identifier.isNone && r.url.isNone then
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
      if r.identifier.isNone && r.url.isNone then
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
