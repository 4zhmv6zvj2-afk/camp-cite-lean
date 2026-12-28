import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G24

private def formatWebsite (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let sep : List RefSegment :=
    if r.creators.isEmpty then [] else [.plain (periodOrEmpty title)]
  head ++ sep ++ availabilitySegments r.doi r.url r.accessedDate true

-- CTR 13th G24.5: when both author and title are missing, lead with the bare URL and omit `Available at:`.
private def formatBareUrlSite (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let leadTxt : CleanText :=
    match r.url, r.doi with
    | some u, _ => u.raw
    | none, some d => d.raw
    | none, none => r.title.renderSentenceCase
  let accSeg : List RefSegment := match r.accessedDate with
    | some acc => [.accessed acc]
    | none => []
  [.plain (CleanText.concat [leadTxt, ct " ", yr])] ++ accSeg

private def formatBlogPost (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let contOpt := nonEmptyContainer r.containerTitle
  let dmOpt := dateStatusDayMonth r.date
  let head := articleHeadTerm listAll r suffix title (contOpt.isSome || dmOpt.isSome)
  let siteSeg : List RefSegment := match contOpt with
    | some s => [.italic s.render]
    | none => []
  let dmSeg : List RefSegment := match dmOpt with
    | some dm =>
      let lead := if siteSeg.isEmpty then ct "" else ct ", "
      [.plain (CleanText.concat [lead, dm, periodOrEmpty dm])]
    | none =>
      match contOpt with
      | some s => [.plain (periodOrEmpty s.render)]
      | none => []
  head ++ siteSeg ++ dmSeg ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatWiki (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let artTitle := r.title.renderSentenceCase
  let wikiSeg : List RefSegment := match nonEmptyContainer r.containerTitle with
    | some w => [.plain (ct " "), .italic w.render, .plain (periodOrEmpty w.render)]
    | none => [.plain (ct ".")]
  [.plain (CleanText.concat [ct "'", artTitle, ct "' ", yr])] ++
  wikiSeg ++ availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G24Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g24_1 | .g24_2 | .g24_3 | .g24_4 => formatWebsite listAll r suffix
  | .g24_5 => formatBareUrlSite r suffix
  | .g24_6 => formatBlogPost listAll r suffix
  | .g24_7 => formatWiki r suffix

def requireAccessedForDoi (_ : G24Sub) : Bool := true

def diagnose (sub : G24Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    match sub with
    | .g24_5 => []
    | _ =>
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required website, blog post, or wiki title is missing." r.id]
      else []
  let missContainer :=
    match sub with
    | .g24_6 | .g24_7 =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE" "Required site or wiki name is missing." r.id]
      else []
    | _ => []
  let missUrl :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_ONLINE_LOCATION"
        "Web resource (G24) should include a URL." r.id .warning]
    else []
  missTitle ++ missContainer ++ missUrl

end G24

end CampCite.CTR13.Sections
