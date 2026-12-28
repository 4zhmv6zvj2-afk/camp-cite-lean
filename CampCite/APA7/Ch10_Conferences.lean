import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Conferences

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

/-- APA 7th §10.5 published conference proceedings: periodical layout when serial metadata set & no `editors`, else edited book. -/
def formatProceedings (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.plain titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let isSerial :=
    r.editors.isEmpty &&
    (r.volume.isSome || r.issue.isSome || r.supplement.isSome || r.articleNumber.isSome ||
     (r.locator.isSome && r.publisher.isNone && r.institution.isNone))
  let bodyPart : List APASegment :=
    if isSerial then
      let src := journalSourceBlock r
      if src.isEmpty then [] else [.plain (ct " ")] ++ src
    else
      let src := bookChapterSourceBlock r
      let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
      let pubOpt := match r.publisher with | some p => some p | none => r.institution
      srcPart ++ publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ bodyPart ++ avail ++ orig

/-- APA 7th §10.5 unpublished conference presentation / poster / keynote. -/
def formatPresentation (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat
        [translatedTitleText r,
         stackedBracketsText r.descriptors r.genre (some (ct "Conference presentation"))]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let cleanConf := fun (t : CleanText) => nonEmptyField? (stripTrailingCommasAndDotsClean t)
  let confParts :=
    [r.conferenceName.bind cleanConf,
     r.conferenceLocation.bind cleanConf].filterMap id
  let venuePart : List APASegment :=
    if !confParts.isEmpty then
      [.plain (CleanText.append (ct " ") (appendPeriodSafe (CleanText.intercalate (ct ", ") confParts)))]
    else
      let pubOpt := match r.publisher with
        | some p => some p
        | none => match r.institution with | some i => some i | none => r.archive
      publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ venuePart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required conference paper or presentation title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Conferences
