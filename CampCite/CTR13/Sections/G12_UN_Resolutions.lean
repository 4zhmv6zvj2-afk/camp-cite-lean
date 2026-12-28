import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G12

private def resolutionClause (v : Option CleanText) : List RefSegment :=
  match v with
  | none => []
  | some t =>
    if t.isEmpty then []
    else
      let label :=
        if listHasPrefix t.chars "Resolution ".toList then t
        else CleanText.append (ct "Resolution ") t
      [.plain (CleanText.concat [ct " ", label, periodOrEmpty label])]

def requireAccessedForDoi : Bool := false

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let titleDot : List RefSegment :=
    if r.creators.isEmpty then [.plain (ct ".")]
    else [.plain (periodOrEmpty r.title.renderSentenceCase)]
  head ++ titleDot ++ resolutionClause r.identifier ++
  availabilitySegments r.doi r.url r.accessedDate false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required UN resolution title is missing." r.id]
    else []
  let missId :=
    match r.identifier with
    | some t =>
      if t.isEmpty then
        [missingDiag "MISSING_RESOLUTION_NO"
          "UN resolution (G12) should provide a resolution number (e.g. A/RES/...)." r.id .warning]
      else []
    | none =>
      [missingDiag "MISSING_RESOLUTION_NO"
        "UN resolution (G12) should provide a resolution number (e.g. A/RES/...)." r.id .warning]
  missTitle ++ missId

end G12

end CampCite.CTR13.Sections
