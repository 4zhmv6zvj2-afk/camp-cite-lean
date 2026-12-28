import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G21

def requireAccessedForDoi : G21Sub → Bool
  | .g21_1 | .g21_2 | .g21_3 => true
  | .g21_4 | .g21_5 | .g21_6 | .g21_7 => false

private def pickTag (primary : Option CleanText) (secondary : Option CleanText)
    (fallback : CleanText) : CleanText :=
  match firstNonEmptyOpt primary secondary with
  | some t => t
  | none => fallback

private def formatRadio (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let channel := match r.publisher with
    | some p => if p.isEmpty then r.containerTitle.map ContainerTitle.render else some p
    | none => r.containerTitle.map ContainerTitle.render
  let chanSeg : List RefSegment := match channel with
    | some ch => if ch.isEmpty then [] else [.plain (CleanText.append (ct " ") ch)]
    | none => []
  let tail := commaTail [dateStatusDayMonth r.date, r.eventDate]
  head ++ chanSeg ++ tail ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatPodcast (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.formatTag r.medium (ct "Podcast")
  let dm := match r.eventDate with
    | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
    | none => dateStatusDayMonth r.date
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause dm ++
  availabilitySegments r.doi r.url r.accessedDate true

private def trackOrAlbumHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  match r.containerTitle with
  | some album =>
    articleHead listAll r suffix title ++ [.italic album.render]
  | none =>
    italicWorkHead listAll r suffix title

private def formatStreaming (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := trackOrAlbumHead listAll r suffix
  let avail := match nonEmpty r.collectionName, r.doi, r.url with
    | some svc, none, none => serviceAvailableAt (some svc) false r.accessedDate
    | _, _, _ => availabilitySegments r.doi r.url r.accessedDate true
  let endDot : List RefSegment := match nonEmptyContainer r.containerTitle with
    | some album => [.plain (periodOrEmpty album.render)]
    | none =>
      if r.creators.isEmpty then [.plain (ct ".")]
      else [.plain (periodOrEmpty r.title.renderSentenceCase)]
  head ++ endDot ++ avail

private def formatPhysicalRecording (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := trackOrAlbumHead listAll r suffix
  let tag := pickTag r.formatTag r.medium (ct "CD")
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause r.description ++
  optPlainClause r.eventDate ++
  optPlainClause r.publisher

private def formatScoreOrLibretto (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag (ct "Musical score")
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause r.description ++
  optPlainClause r.publisher

private def formatLinerNotes (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [quotedTitle title, ct " ", yr, ct "."])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " ", quotedTitle title, ct "."])]
  let recSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some c => [.plain (ct " In "), .italic c.render]
  let tag := pickTag r.formatTag r.medium (ct "CD liner notes")
  head ++ recSeg ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause r.publisher

def format (listAll : Bool) (sub : G21Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g21_1 => formatRadio listAll r suffix
  | .g21_2 => formatPodcast listAll r suffix
  | .g21_3 => formatStreaming listAll r suffix
  | .g21_4 => formatPhysicalRecording listAll r suffix
  | .g21_5 => formatScoreOrLibretto listAll r suffix
  | .g21_6 => G01.format listAll .g1_1 r suffix
  | .g21_7 => formatLinerNotes listAll r suffix

def diagnose (sub : G21Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required audio source title is missing." r.id]
    else []
  let missExtra := match sub with
    | .g21_2 =>
      if r.doi.isNone && r.url.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Podcast (G21.2) should provide a URL." r.id .warning]
      else []
    | .g21_3 =>
      if isMissingText r.collectionName && r.doi.isNone && r.url.isNone then
        [missingDiag "MISSING_STREAMING_SERVICE"
          "Music streaming entry (G21.3) should specify a streaming service or URL." r.id .warning]
      else []
    | .g21_7 =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Liner notes (G21.7) require the host recording title." r.id]
      else []
    | _ => []
  missTitle ++ missExtra

end G21

end CampCite.CTR13.Sections
