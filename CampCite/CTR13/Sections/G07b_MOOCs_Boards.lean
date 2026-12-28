import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books
import CampCite.CTR13.Sections.G02_Periodicals

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G07b

private def formatLearningSupport (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let contOpt := nonEmptyContainer r.containerTitle
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase contOpt.isSome
  let modSeg : List RefSegment := match contOpt with
    | none => []
    | some m => [.italic m.render, .plain (periodOrEmpty m.render)]
  head ++ modSeg ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatDiscussionBoard (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let boardOpt := nonEmpty r.collectionName
  let contOpt := nonEmptyContainer r.containerTitle
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase
    (boardOpt.isSome || contOpt.isSome)
  let boardSeg : List RefSegment := match boardOpt with
    | none => []
    | some b => [.italic b]
  let modSeg : List RefSegment := match contOpt with
    | none =>
      match boardOpt with
      | none => []
      | some b => [.plain (periodOrEmpty b)]
    | some m =>
      let sep := if boardSeg.isEmpty then ct "in " else ct ", in "
      [.plain sep, .italic m.render, .plain (periodOrEmpty m.render)]
  head ++ boardSeg ++ modSeg ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatMooc (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := match r.formatTag with
    | some t => if t.isEmpty then ct "MOOC" else t
    | none => ct "MOOC"
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G07Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 => []
  | .g7_6 => formatLearningSupport listAll r suffix
  | .g7_7 => Sections.G02.format listAll .g2_1 r suffix
  | .g7_8 => Sections.G01.format listAll .g1_6 r suffix
  | .g7_9 => formatDiscussionBoard listAll r suffix
  | .g7_10 => formatMooc listAll r suffix

def requireAccessedForDoi : G07Sub → Bool
  | .g7_6 | .g7_9 | .g7_10 => true
  | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 | .g7_7 | .g7_8 => false

def diagnose (sub : G07Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 => []
  | .g7_6 =>
    (if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required learning support item title is missing." r.id]
     else []) ++
    (if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required support module title is missing." r.id]
     else [])
  | .g7_7 => Sections.G02.diagnose .g2_1 r
  | .g7_8 => Sections.G01.diagnose .g1_6 r
  | .g7_9 =>
    (if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required discussion message title is missing." r.id]
     else []) ++
    (if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required module title is missing." r.id]
     else [])
  | .g7_10 =>
    (if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required MOOC course title is missing." r.id]
     else []) ++
    (if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_ONLINE_LOCATION" "MOOC (G7.10) should provide a URL." r.id .warning]
     else [])

end G07b

end CampCite.CTR13.Sections
