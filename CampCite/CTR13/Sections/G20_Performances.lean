import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G20

def requireAccessedForDoi : G20Sub → Bool
  | .g20_1 | .g20_2 | .g20_3 | .g20_4 => true
  | .g20_5 => false

private def perfBracket (r : CTRRecord) : List RefSegment :=
  let dateOpt := match r.eventDate with
    | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
    | none => dateStatusDayMonth r.date
  match r.venue, dateOpt with
  | some v, some d =>
    if v.isEmpty then [.plain (CleanText.concat [ct " [", d, ct "]."])]
    else
      let sep := if endsWithDotChars v.chars then ct " " else ct ". "
      [.plain (CleanText.concat [ct " [", v, sep, d, ct "]."])]
  | some v, none =>
    if v.isEmpty then [] else [.plain (CleanText.concat [ct " [", v, ct "]."])]
  | none, some d => [.plain (CleanText.concat [ct " [", d, ct "]."])]
  | none, none => [.plain (ct ".")]

private def formatLivePerformance (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  -- CTR 13th G20.1: omit the period after the title when no attribution clause precedes `[Venue. Date].`.
  let attrSeg : List RefSegment := match r.description with
    | some d =>
      if d.isEmpty then []
      else [.plain (CleanText.concat [periodOrEmpty title, ct " ", d])]
    | none => []
  head ++ attrSeg ++ perfBracket r ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G20Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g20_1 | .g20_2 | .g20_3 | .g20_4 => formatLivePerformance listAll r suffix
  | .g20_5 => []

def diagnose (sub : G20Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g20_1 | .g20_2 | .g20_3 | .g20_4 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required performance title is missing." r.id]
      else []
    let missVenue :=
      if r.venue.isNone then
        [missingDiag "MISSING_VENUE"
          "Live performance (G20) should specify a venue/location." r.id .warning]
      else []
    missTitle ++ missVenue
  | .g20_5 => []

end G20

end CampCite.CTR13.Sections
