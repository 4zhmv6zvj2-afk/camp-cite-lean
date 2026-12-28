import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G18

def requireAccessedForDoi : G18Sub → Bool
  | .g18_2 | .g18_4 => true
  | .g18_1 | .g18_3 | .g18_5 => false

private def formatSurveyMap (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let mapMeta := commaTail [r.identifier, r.description]
  let pubSeg : List RefSegment := match r.publisher, r.series with
    | some p, some s =>
      if p.isEmpty then
        if s.isEmpty then [] else [.plain (CleanText.concat [ct " (", s, ct ")."])]
      else if s.isEmpty then optPlainClause (some p)
      else [.plain (CleanText.concat [ct " ", p, ct " (", s, ct ")."])]
    | some p, none => optPlainClause (some p)
    | none, some s =>
      if s.isEmpty then [] else [.plain (CleanText.concat [ct " (", s, ct ")."])]
    | none, none => []
  head ++ mapMeta ++ pubSeg

private def formatOnlineMap (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let recWithAuthor :=
    if r.creators.isEmpty then
      match r.publisher with
      | some p => if p.isEmpty then r else { r with creators := [.organisation { name := p }] }
      | none => r
    else r
  let title := recWithAuthor.title.renderSentenceCase
  let head := italicWorkHead listAll recWithAuthor suffix title
  head ++ commaTail [r.identifier, r.description] ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatGisMap (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let dot : List RefSegment := if title.isEmpty then [] else [.plain (periodOrEmpty title)]
  let datafileSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some c =>
      let txt := c.render
      if txt.isEmpty then [] else [.plain (ct " "), .italic txt, .plain (periodOrEmpty txt)]
  let softwareSeg : List RefSegment := match r.medium with
    | none => []
    | some m =>
      if m.isEmpty then []
      else [.plain (ct " Using: "), .italic m, .plain (periodOrEmpty m)]
  head ++ dot ++ optPlainClause r.description ++ datafileSeg ++ softwareSeg ++
  optPlainClause r.publisher

private def formatMapDataset (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := match r.formatTag with
    | some t => if t.isEmpty then ct "Dataset" else t
    | none => ct "Dataset"
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G18Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g18_1 => formatSurveyMap listAll r suffix
  | .g18_2 => formatOnlineMap listAll r suffix
  | .g18_3 => formatGisMap listAll r suffix
  | .g18_4 => formatMapDataset listAll r suffix
  | .g18_5 => G01.format listAll .g1_1 r suffix

def diagnose (sub : G18Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required map or atlas title is missing." r.id]
    else []
  let missOnline := match sub with
    | .g18_2 | .g18_4 =>
      if r.doi.isNone && r.url.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Online map or map dataset should provide a DOI or URL." r.id .warning]
      else []
    | _ => []
  missTitle ++ missOnline

end G18

end CampCite.CTR13.Sections
