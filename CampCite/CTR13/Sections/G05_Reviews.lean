import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G05

private def reviewDateMeta (r : CTRRecord) : Option CleanText :=
  match r.eventDate with
  | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
  | none => dateStatusDayMonth r.date

private def formatReview (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (forceAccessedWithDoi : Bool) : List RefSegment :=
  let yr := yearParen r.date suffix
  let revTitle := r.title.renderSentenceCase
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      if revTitle.isEmpty then [.plain (CleanText.append yr (ct " "))]
      else [.plain (CleanText.concat [ct "'", revTitle, ct "' ", yr, ct ". "])]
    else if revTitle.isEmpty then
      formatRefCreators listAll r.creators ++ [.plain (CleanText.concat [ct " ", yr, ct " "])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", revTitle, ct "'. "])]
  let workOpt := nonEmpty r.description
  let workSeg : List RefSegment := match workOpt with
    | none => []
    | some w => [.plain (ct "Review of "), .italic w]
  let workDot : List RefSegment := match workOpt with
    | none => []
    | some w => [.plain (periodOrEmpty w)]
  let attribSeg : List RefSegment := match nonEmpty r.recipient with
    | none => workDot
    | some a =>
      if workSeg.isEmpty then [.plain (CleanText.concat [a, periodOrEmpty a])]
      else [.plain (CleanText.concat [ct ", ", a, periodOrEmpty a])]
  let venueSeg := optPlainClause r.venue
  let pubSeg : List RefSegment := match nonEmptyContainer r.containerTitle with
    | none => []
    | some p =>
      let vi := volumeIssueText r.volume r.issue
      let dm := reviewDateMeta r
      let locOpt := r.locator.map (fun l => l.renderInRef)
      let leadSpace : List RefSegment :=
        if workSeg.isEmpty && attribSeg.isEmpty && venueSeg.isEmpty then []
        else [.plain (ct " ")]
      leadSpace ++ [.italic p.render] ++ parenClause r.edition ++
      commaTail [vi, dm, locOpt]
  lead ++ workSeg ++ attribSeg ++ venueSeg ++ pubSeg ++
  availabilitySegments r.doi r.url r.accessedDate forceAccessedWithDoi

private def formatProductReview (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let titleDot : List RefSegment :=
    if r.creators.isEmpty then [] else [.plain (periodOrEmpty title)]
  head ++ titleDot ++ availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G05Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g5_1 | .g5_2 | .g5_3 | .g5_4 => formatReview listAll r suffix false
  -- CTR 13th G5.5/G5.6: cover blurbs and book-cover review comments reference the book (G1.1).
  | .g5_5 | .g5_6 => Sections.G01.format listAll .g1_1 r suffix
  | .g5_7 => formatProductReview listAll r suffix

def requireAccessedForDoi : G05Sub → Bool
  | .g5_1 | .g5_2 | .g5_3 | .g5_4 | .g5_5 | .g5_6 => false
  | .g5_7 => true

def diagnose (sub : G05Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g5_1 | .g5_2 | .g5_3 | .g5_4 =>
    if isMissingText r.description then
      [missingDiag "MISSING_REVIEWED_WORK"
        "Review (G5.1-G5.4) should specify the title of the reviewed work in description." r.id]
    else []
  | .g5_5 | .g5_6 => Sections.G01.diagnose .g1_1 r
  | .g5_7 =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required product review title is missing." r.id]
    else []

end G05

end CampCite.CTR13.Sections
