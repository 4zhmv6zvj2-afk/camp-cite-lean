import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Theses

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

private def stripPubNoPrefix (t : CleanText) : Option CleanText :=
  let cleaned := stripLeadingPrefixes
    (["publication number ", "publication no. ", "publication no ",
      "publication no.", "pub. no. ", "pub. no ", "pub. no.",
      "pub no. ", "pub no ", "number ", "no. ", "no ", "no."].map String.toList)
    (Title.trimCollapseClean t) false
  substantiveText? cleaned

/-- APA 7th §10.6 published thesis/dissertation: `*Title* (Publication No. ...) [Doctoral dissertation, University]. Archive. URL` -/
def formatPublished (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let instOpt := (match r.institution with | some i => some i | none => r.publisher).bind fun x =>
    nonEmptyField? (stripTrailingCommasAndDotsClean x)
  let genreTxt := match r.genre.bind cleanGenre? with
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
      let pubNoSeg : List APASegment := match r.reportNumber.bind stripPubNoPrefix with
        | some pn => [.plain (CleanText.concat [ct " (Publication No. ", pn, ct ")"])]
        | none => []
      let descSeg : List APASegment :=
        if r.descriptors.isEmpty then []
        else
          let ds := stackedBracketsText r.descriptors none
          if ds.isEmpty then [] else [.plain ds]
      let thesisBracket : List APASegment :=
        [.plain (CleanText.concat [ct " [", CleanText.intercalate (ct ", ") bracketParts, ct "]"])]
      titleWithSuffixSegs [.italic titleTxt] (transSeg ++ pubNoSeg ++ descSeg ++ thesisBracket)
  let head := formatAuthorDateHead r suffix titleSegs
  let archPart : List APASegment := match r.archive.bind (fun a => nonEmptyField? (stripTrailingCommasAndCollapseDots a)) with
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
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let instPart := publisherSegs r instOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ instPart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required thesis or dissertation title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Theses
