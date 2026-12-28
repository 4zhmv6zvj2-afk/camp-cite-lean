import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G04

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let titleDot : List RefSegment :=
    if r.creators.isEmpty then [] else [.plain (periodOrEmpty title)]
  let degree : Option CleanText := match r.description, r.formatTag with
    | some d, _ => if d.isEmpty then r.formatTag else some d
    | none, t => t
  head ++ titleDot ++ optPlainClause degree ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

def requireAccessedForDoi : Bool := true

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required thesis or dissertation title is missing." r.id]
    else []
  let missDegree :=
    if r.description.isNone && r.formatTag.isNone then
      [missingDiag "MISSING_DEGREE_STATEMENT"
        "Thesis/dissertation (G4) should specify a degree statement." r.id .warning]
    else []
  let missInst :=
    if r.publisher.isNone then
      [missingDiag "MISSING_INSTITUTION"
        "Thesis/dissertation (G4) should specify a degree-awarding institution." r.id .warning]
    else []
  missTitle ++ missDegree ++ missInst

end G04

end CampCite.CTR13.Sections
