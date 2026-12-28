import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G09

private def formatCreatorWithCountry (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  let yr := yearParen r.date suffix
  if r.creators.isEmpty then
    titleSeg ++ [.plain (CleanText.append (ct " ") yr)]
  else
    let jur := match nonEmpty r.jurisdiction with
      | some j => [.plain (CleanText.concat [ct " (", j, ct ")"])]
      | none => []
    formatRefCreators listAll r.creators ++ jur ++
    [.plain (CleanText.concat [ct " ", yr, ct " "])] ++ titleSeg

private def titleDot (r : CTRRecord) : List RefSegment :=
  if r.creators.isEmpty then [.plain (ct ".")]
  else [.plain (periodOrEmpty r.title.renderSentenceCase)]

private def formatSimpleOnlineReport (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  italicWorkHead listAll r suffix r.title.renderSentenceCase ++
  titleDot r ++
  optPlainClause r.identifier ++
  optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatTerminalReport (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  italicWorkHead listAll r suffix r.title.renderSentenceCase ++
  titleDot r ++
  match nonEmpty r.collectionName with
  | some svc => serviceAvailableAt (some svc) true r.accessedDate
  | none => availabilitySegments r.doi r.url r.accessedDate false

def requireAccessedForDoi (_sub : G09Sub) : Bool := false

def format (listAll : Bool) (sub : G09Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g9_1 =>
    formatCreatorWithCountry listAll r suffix ++
    titleDot r ++
    optPlainClause r.identifier ++
    optPlainClause r.publisher ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g9_2 =>
    formatSimpleOnlineReport listAll r suffix
  | .g9_3 =>
    italicWorkHead listAll r suffix r.title.renderSentenceCase ++
    titleDot r ++
    optPlainClause r.series ++
    optPlainClause r.identifier ++
    optPlainClause r.publisher ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g9_4 =>
    let meetingDate := match nonEmpty r.eventDate with
      | some d => some d
      | none => dateStatusDayMonth r.date
    italicWorkHead listAll r suffix r.title.renderSentenceCase ++
    titleDot r ++
    optPlainClause meetingDate ++
    optPlainClause r.publisher ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g9_5 | .g9_6 =>
    formatSimpleOnlineReport listAll r suffix
  | .g9_7 =>
    formatTerminalReport listAll r suffix

def diagnose (sub : G09Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required report title is missing." r.id]
    else []
  let missService :=
    match sub with
    | .g9_7 =>
      if (nonEmpty r.collectionName).isNone then
        [missingDiag "MISSING_DATABASE_NAME"
          "Terminal-based database report (G9.7) requires a database name." r.id .warning]
      else []
    | _ => []
  missTitle ++ missService

end G09

end CampCite.CTR13.Sections
