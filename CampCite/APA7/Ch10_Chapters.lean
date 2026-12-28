import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Chapters

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

def titleBlock (r : APARecord) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  if titleTxt.isEmpty then []
  else
    let trParen := translatorsParenSeg r
    let tb := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
    let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
    appendTerminalPeriodSegs ([.plain titleTxt] ++ trParen ++ tbSeg)

/-- APA 7th §10.3: edited book chapter with natural-order editors and `p.`/`pp.` pages. -/
def format (r : APARecord) (suffix : Option Char) : List APASegment :=
  let head := formatAuthorDateHead r suffix (titleBlock r)
  let src := bookChapterSourceBlock r
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let pubPart := publisherSegs r r.publisher
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ srcPart ++ pubPart ++ avail ++ orig

def diagnose (r : APARecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then [missingDiag "MISSING_TITLE" "Required chapter title is missing." r.id]
    else []
  let dBook :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required edited book title is missing." r.id]
    else []
  dTitle ++ dBook

end CampCite.APA7.Ch10_Chapters
