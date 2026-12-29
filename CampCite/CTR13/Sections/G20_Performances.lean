import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G20

def requireAccessedForDoi (_sub : G20Sub) : Bool := true

private def perfBracket (useComma : Bool) (r : CTRRecord) : List RefSegment :=
  let dateOpt := match nonEmpty r.eventDate with
    | some d => some d
    | none => dateStatusDayMonth r.date
  match nonEmpty r.venue, dateOpt with
  | some v, some d =>
    let sep :=
      if endsWithTerminalPunct v.chars then ct " "
      else if useComma then ct ", "
      else ct ". "
    [.plain (CleanText.concat [ct " [", v, sep, d, ct "]."])]
  | some v, none => [.plain (CleanText.concat [ct " [", v, ct "]."])]
  | none, some d => [.plain (CleanText.concat [ct " [", d, ct "]."])]
  | none, none => [.plain (ct ".")]

private def formatLivePerformance (listAll : Bool) (useComma : Bool) (r : CTRRecord)
    (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  -- CTR 13th G20.1: omit the period after the title when no attribution clause precedes `[Venue. Date].`.
  let attrSeg : List RefSegment := match r.description with
    | some d =>
      if d.isEmpty then []
      else [.plain (CleanText.concat [periodOrEmpty title, ct " ", d])]
    | none => []
  head ++ attrSeg ++ perfBracket useComma r ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G20Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  -- CTR 13th G20.5 separates circus location and date with a comma rather than a period.
  formatLivePerformance listAll (sub == .g20_5) r suffix

def diagnose (_sub : G20Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required performance title is missing." r.id]
    else []
  let missVenue :=
    if isMissingText r.venue then
      [missingDiag "MISSING_VENUE"
        "Live performance (G20) should specify a venue/location." r.id .warning]
    else []
  missTitle ++ missVenue

end G20

end CampCite.CTR13.Sections
