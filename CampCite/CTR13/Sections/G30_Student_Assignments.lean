import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G30

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct "."])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'."])]
  let contOpt := nonEmptyContainer r.containerTitle
  let modSeg : List RefSegment := match contOpt with
    | some modDeg => [.plain (ct " Assignment for "), .italic modDeg.render]
    | none => []
  let instSeg : List RefSegment := match nonEmpty r.publisher with
    | some inst =>
      if modSeg.isEmpty then [.plain (CleanText.concat [ct " ", inst, periodOrEmpty inst])]
      else [.plain (CleanText.concat [ct ", ", inst, periodOrEmpty inst])]
    | none =>
      match contOpt with
      | some modDeg => [.plain (periodOrEmpty modDeg.render)]
      | none => []
  head ++ modSeg ++ instSeg ++ [.plain (ct " Unpublished.")]

def requireAccessedForDoi : Bool := false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required assignment title is missing." r.id]
    else []
  let missModule :=
    if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE"
        "Student assignment (G30) should specify module and degree." r.id .warning]
    else []
  let missInst :=
    if isMissingText r.publisher then
      [missingDiag "MISSING_PUBLISHER"
        "Student assignment (G30) should specify an institution." r.id .warning]
    else []
  missTitle ++ missModule ++ missInst

end G30

end CampCite.CTR13.Sections
