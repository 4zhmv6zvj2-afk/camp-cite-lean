import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G14

def requireAccessedForDoi : Bool := false

def format (_listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let pub := match r.containerTitle with
    | some c => c.render
    | none => ct "International Court of Justice cases"
  let docType := match nonEmpty r.description with
    | some d => some d
    | none => nonEmpty r.eventDate
  [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " "]),
   .italic pub,
   .plain (periodOrEmpty pub)] ++
  optPlainClause docType ++
  availabilitySegments r.doi r.url r.accessedDate false

def diagnose (r : CTRRecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required ICJ case name is missing." r.id]
  else []

end G14

end CampCite.CTR13.Sections
