import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G19a

def requireAccessedForDoi : G19Sub → Bool
  | .g19_1a | .g19_3 | .g19_4 => true
  | _ => false

private def pickTag (primary : Option CleanText) (secondary : Option CleanText)
    (fallback : Option CleanText := none) : Option CleanText :=
  match primary with
  | some t =>
    if !t.isEmpty then some t
    else match secondary with
      | some s => if s.isEmpty then fallback else some s
      | none => fallback
  | none =>
    match secondary with
    | some s => if s.isEmpty then fallback else some s
    | none => fallback

private def formatExhibition (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let defaultTag := if r.url.isSome || r.doi.isSome then ct "Online exhibition" else ct "Exhibition"
  let tag := pickTag r.formatTag r.medium (some defaultTag)
  head ++ bracketTag tag ++ [.plain (ct ".")] ++
  optPlainClause r.venue ++
  optPlainClause r.eventDate ++
  availabilitySegments r.doi r.url r.accessedDate true

-- CTR 13th G19.1b/G19.2: location is followed directly by `(Viewed: date).` with no intervening period.
private def formatViewedArtWork (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : Option CleanText) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag defaultTag
  let tagDot : List RefSegment := if tag.isSome then bracketTag tag ++ [.plain (ct ".")] else [.plain (ct ".")]
  let locAndViewed : List RefSegment := match r.venue, r.accessedDate with
    | some v, some d =>
      if v.isEmpty then [.plain (CleanText.concat [ct " (Viewed: ", d.formatAccessed, ct ")."])]
      else [.plain (CleanText.concat [ct " ", v, ct " (Viewed: ", d.formatAccessed, ct ")."])]
    | some v, none => optPlainClause (some v)
    | none, some d => [.plain (CleanText.concat [ct " (Viewed: ", d.formatAccessed, ct ")."])]
    | none, none => []
  head ++ tagDot ++ locAndViewed

private def formatOnlineArtWork (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : Option CleanText) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag defaultTag
  let tagDot : List RefSegment := if tag.isSome then bracketTag tag ++ [.plain (ct ".")] else [.plain (ct ".")]
  head ++ tagDot ++ availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G19Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g19_1a => formatExhibition listAll r suffix
  | .g19_1b => formatViewedArtWork listAll r suffix (some (ct "Installation"))
  | .g19_2 => formatViewedArtWork listAll r suffix none
  | .g19_3 => formatOnlineArtWork listAll r suffix none
  | .g19_4 => formatOnlineArtWork listAll r suffix (some (ct "Digital art"))
  | _ => []

def diagnose (sub : G19Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required exhibition or artwork title is missing." r.id]
      else []
    let missExtra := match sub with
      | .g19_1a | .g19_1b | .g19_2 =>
        if r.venue.isNone then
          [missingDiag "MISSING_VENUE"
            "Exhibition, installation, or original artwork should specify a location/venue." r.id .warning]
        else []
      | .g19_3 | .g19_4 =>
        if r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "Online or digital artwork should provide a DOI or URL." r.id .warning]
        else []
      | _ => []
    missTitle ++ missExtra
  | _ => []

end G19a

end CampCite.CTR13.Sections
