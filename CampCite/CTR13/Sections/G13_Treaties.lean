import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G13

private def treatyNoClause (v : Option CleanText) : List RefSegment :=
  match nonEmpty v with
  | none => []
  | some t =>
    let label :=
      if listHasPrefix t.chars "Treaty ".toList then t
      else CleanText.append (ct "Treaty no. ") t
    [.plain (CleanText.concat [ct " ", label, periodOrEmpty label])]

def requireAccessedForDoi : Bool := false

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let pubSeg : List RefSegment := match r.containerTitle with
    | some c => [.plain (ct " "), .italic c.render]
    | none => []
  let tail := commaTail [nonEmpty r.volume, nonEmpty r.issue, r.locator.map Locator.renderInRef]
  head ++ treatyNoClause r.identifier ++ pubSeg ++ tail ++
  availabilitySegments r.doi r.url r.accessedDate false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required treaty or convention title is missing." r.id]
    else []
  let missSeries :=
    if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_PUBLICATION_TITLE"
        "Treaty (G13) should specify a treaty series publication title." r.id .warning]
    else []
  missTitle ++ missSeries

end G13

end CampCite.CTR13.Sections
