import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G16

-- CTR 13th G16: organisation authors may display `[SHORT]` abbreviation after full name.
private def formatG16Creators (listAll : Bool) (cs : List Contributor) : List RefSegment :=
  match cs with
  | [.organisation o] =>
    match nonEmpty o.shortName with
    | some sn => [.plain (CleanText.concat [o.name, ct " [", sn, ct "]"])]
    | none => [.plain o.name]
  | _ => formatRefCreators listAll cs

def requireAccessedForDoi : Bool := false

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  let head : List RefSegment :=
    if r.creators.isEmpty then
      titleSeg ++ [.plain (CleanText.concat [ct " ", yr, ct "."])]
    else
      formatG16Creators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " "])] ++
      titleSeg ++
      [.plain (periodOrEmpty title)]
  let pubNo := match nonEmpty r.series with
    | some s => some s
    | none => nonEmpty r.identifier
  head ++ optPlainClause pubNo ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate false

def diagnose (r : CTRRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required protocol or guideline title is missing." r.id]
  else []

end G16

end CampCite.CTR13.Sections
