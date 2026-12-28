import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G31

private def ensureBrackets (t : CleanText) : CleanText :=
  if t.isEmpty then t
  else if listHasPrefix t.chars ['['] && t.chars.getLast? == some ']' then t
  else CleanText.concat [ct "[", t, ct "]"]

private def formatBracketedCreators (listAll : Bool) (cs : List Contributor) : List RefSegment :=
  match cs with
  | [.organisation o] => [.plain (ensureBrackets o.name)]
  | _ => formatRefCreators listAll cs

-- CTR 13th G31: retains location (city or county for anonymity) before `[Producer]`.
def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  let head : List RefSegment :=
    if r.creators.isEmpty then
      titleSeg ++ [.plain (CleanText.concat [ct " ", yr, ct "."])]
    else
      formatBracketedCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " "])] ++
      titleSeg ++ [.plain (periodOrEmpty title)]
  let locPubSeg : List RefSegment :=
    match r.venue, r.publisher with
    | some v, some p =>
      if v.isEmpty && p.isEmpty then []
      else if v.isEmpty then [.plain (CleanText.concat [ct " ", ensureBrackets p, ct "."])]
      else if p.isEmpty then [.plain (CleanText.concat [ct " ", v, ct "."])]
      else [.plain (CleanText.concat [ct " ", v, ct ": ", ensureBrackets p, ct "."])]
    | some v, none =>
      if v.isEmpty then [] else [.plain (CleanText.concat [ct " ", v, ct "."])]
    | none, some p =>
      if p.isEmpty then [] else [.plain (CleanText.concat [ct " ", ensureBrackets p, ct "."])]
    | none, none => []
  head ++ locPubSeg ++ [.plain (ct " Unpublished.")]

def requireAccessedForDoi : Bool := false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required anonymised title is missing." r.id]
    else []
  let missAgency :=
    if r.creators.isEmpty then
      [missingDiag "MISSING_CREATOR"
        "Confidential source (G31) should specify an anonymised agency." r.id .warning]
    else []
  missTitle ++ missAgency

end G31

end CampCite.CTR13.Sections
