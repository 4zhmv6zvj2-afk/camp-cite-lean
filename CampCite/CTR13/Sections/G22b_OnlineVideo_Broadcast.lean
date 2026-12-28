import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G22b

private def directorClause (r : CTRRecord) : Option CleanText :=
  match r.editors with
  | [] =>
    match r.description with
    | some d => if d.isEmpty then none else some d
    | none => none
  | es =>
    let names := es.map fun c => match c with
      | .person p => personInitialsFirst p
      | .organisation o => o.name
    some (CleanText.append (ct "Directed by ") (joinNamesAnd names))

private def interviewerClause (r : CTRRecord) : Option CleanText :=
  match r.description with
  | some d => if d.isEmpty then none else some d
  | none =>
    match r.editors with
    | [] => none
    | es =>
      let names := es.map fun c => match c with
        | .person p => personInitialsFirst p
        | .organisation o => o.name
      some (CleanText.append (ct "Interviewed by ") (joinNamesAnd names))

private def onlineOrService (r : CTRRecord) : List RefSegment :=
  match r.doi, r.url with
  | none, none => serviceAvailableAt r.collectionName false r.accessedDate
  | _, _ => availabilitySegments r.doi r.url r.accessedDate true

private def formatDirectorsCommentary (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let commTitle :=
    if r.title.isEmpty then ct "Director's commentary" else r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", commTitle, ct "' ", yr, ct ", "])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", commTitle, ct "', "])]
  let filmSeg : List RefSegment := match r.containerTitle with
    | some f => [.italic f.render, .plain (ct ".")]
    | none => []
  let tag := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct "DVD"
  let dirSeg : List RefSegment := match directorClause r with
    | some d => [.plain (CleanText.append (ct " ") d)]
    | none => []
  head ++ filmSeg ++ dirSeg ++
  [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher

private def formatDirectorInterview (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if r.creators.isEmpty then
      if r.title.isEmpty then [.plain yr]
      else
        let t := r.title.renderSentenceCase
        [.plain (CleanText.concat [ct "'", t, ct "' ", yr, ct "."])]
    else
      let titlePart : List RefSegment :=
        if r.title.isEmpty then []
        else
          let t := r.title.renderSentenceCase
          [.plain (CleanText.concat [ct " '", t, ct "'", periodOrEmpty t])]
      formatRefCreators listAll r.creators ++ [.plain (CleanText.append (ct " ") yr)] ++ titlePart
  let iviewSeg := optPlainClause (interviewerClause r)
  let contOpt := nonEmptyContainer r.containerTitle
  let filmSeg : List RefSegment := match contOpt with
    | some f => [.plain (ct " "), .italic f.render]
    | none => []
  let tagSeg : List RefSegment := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => [.plain (CleanText.concat [ct " [", t, ct "]."])]
    | none =>
      match contOpt with
      | some f => [.plain (periodOrEmpty f.render)]
      | none => []
  head ++ iviewSeg ++ filmSeg ++ tagSeg ++ optPlainClause r.publisher ++ onlineOrService r

private def formatOnlineVideoShare (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let sep : List RefSegment :=
    if r.creators.isEmpty then [] else [.plain (periodOrEmpty title)]
  let dmSeg := optPlainClause (dateStatusDayMonth r.date)
  head ++ sep ++ dmSeg ++ onlineOrService r

private def formatTaggedOnlineVideo (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : String) (hDef : isCleanChars defaultTag.toList = true := by decide) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct defaultTag hDef
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G22Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g22_3d => formatDirectorsCommentary listAll r suffix
  | .g22_3e => formatDirectorInterview listAll r suffix
  | .g22_4 => formatOnlineVideoShare listAll r suffix
  | .g22_5 => formatTaggedOnlineVideo listAll r suffix "Online presentation" (by decide)
  | .g22_6 => formatTaggedOnlineVideo listAll r suffix "Vodcast" (by decide)
  | .g22_7 => formatTaggedOnlineVideo listAll r suffix "Screencast" (by decide)
  | .g22_1a | .g22_1b | .g22_1c | .g22_1d | .g22_2a | .g22_2b
  | .g22_3a | .g22_3b | .g22_3c => []

def requireAccessedForDoi : G22Sub → Bool
  | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 => true
  | _ => false

def diagnose (sub : G22Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 =>
    let missTitle :=
      match sub with
      | .g22_3d | .g22_3e => []
      | _ =>
        if r.title.isEmpty then
          [missingDiag "MISSING_TITLE" "Required video or presentation title is missing." r.id]
        else []
    let missFilm :=
      match sub with
      | .g22_3d | .g22_3e =>
        if isMissingContainer r.containerTitle then
          [missingDiag "MISSING_CONTAINER_TITLE" "Required film title is missing." r.id]
        else []
      | _ => []
    let missOnline :=
      match sub with
      | .g22_5 | .g22_6 | .g22_7 =>
        if r.url.isNone && r.doi.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "Online video/presentation should include a URL." r.id .warning]
        else []
      | _ => []
    missTitle ++ missFilm ++ missOnline
  | .g22_1a | .g22_1b | .g22_1c | .g22_1d | .g22_2a | .g22_2b
  | .g22_3a | .g22_3b | .g22_3c => []

end G22b

end CampCite.CTR13.Sections
