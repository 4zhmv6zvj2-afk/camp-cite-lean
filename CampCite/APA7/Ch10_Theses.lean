import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Theses

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

private def stripPubNoPrefix (t : CleanText) : CleanText :=
  let cs := t.chars
  let low := cs.map Title.asciiToLower
  let dropCount : Nat :=
    if listHasPrefix low "publication number ".toList then 19
    else if listHasPrefix low "publication no. ".toList then 16
    else if listHasPrefix low "publication no ".toList then 15
    else if listHasPrefix low "number ".toList then 7
    else if listHasPrefix low "no. ".toList then 4
    else if listHasPrefix low "no ".toList then 3
    else 0
  if dropCount == 0 then t
  else
    let rest := (cs.drop dropCount).dropWhile (fun c => c == ' ')
    match CleanText.ofChars? rest with
    | some r => if r.isEmpty then t else r
    | none => t

/-- APA 7th §10.6 published thesis/dissertation: `*Title* (Publication No. ...) [Doctoral dissertation, University]. Archive. URL` -/
def formatPublished (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let instOpt := match r.institution with | some i => some i | none => r.publisher
  let genreTxt := match r.genre with
    | some g => capitalizeFirstChar g
    | none => ct "Doctoral dissertation"
  let bracketParts :=
    match instOpt with
    | some inst => [genreTxt, inst]
    | none => [genreTxt]
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let pubNoSeg : List APASegment := match r.reportNumber with
        | some pn => [.plain (CleanText.concat [ct " (Publication No. ", stripPubNoPrefix pn, ct ")"])]
        | none => []
      let descSeg : List APASegment :=
        if r.descriptors.isEmpty then []
        else [.plain (stackedBracketsText r.descriptors none)]
      let thesisBracket : List APASegment :=
        [.plain (CleanText.concat [ct " [", CleanText.intercalate (ct ", ") bracketParts, ct "]"])]
      appendTerminalPeriodSegs ([.italic titleTxt] ++ transSeg ++ pubNoSeg ++ descSeg ++ thesisBracket)
  let head := formatAuthorDateHead r suffix titleSegs
  let archPart : List APASegment := match r.archive with
    | some a => [.plain (CleanText.append (ct " ") (appendPeriodSafe a))]
    | none => []
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ archPart ++ avail

/-- APA 7th §10.6 unpublished thesis/dissertation: `*Title* [Unpublished doctoral dissertation]. University.` -/
def formatUnpublished (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let instOpt := match r.institution with | some i => some i | none => r.publisher
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat
        [translatedTitleText r,
         stackedBracketsText r.descriptors r.genre (some (ct "Unpublished doctoral dissertation"))]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      appendTerminalPeriodSegs ([.italic titleTxt] ++ tbSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let instPart := publisherSegs r instOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ instPart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required thesis or dissertation title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Theses
