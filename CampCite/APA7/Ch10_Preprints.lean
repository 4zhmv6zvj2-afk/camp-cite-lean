import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Preprints

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

def stripArxivPrefix (t : CleanText) : CleanText :=
  stripLeadingPrefixes
    (["https://arxiv.org/abs/", "http://arxiv.org/abs/",
      "https://arxiv.org/pdf/", "http://arxiv.org/pdf/",
      "arxiv:", "arxiv "].map String.toList)
    (Title.trimCollapseClean t) false

private def isAsciiAlnum (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def hasDoubleSlash : List Char → Bool
  | '/' :: '/' :: _ => true
  | _ :: rest => hasDoubleSlash rest
  | [] => false

def isValidArxivId (raw : CleanText) : Bool :=
  let bare := (stripArxivPrefix raw).chars
  !bare.isEmpty &&
  bare.all (fun c => isAsciiAlnum c || c == '.' || c == '-' || c == '/') &&
  bare.any isAsciiDigit &&
  bare.head? != some '.' && bare.head? != some '/' &&
  bare.getLast? != some '.' && bare.getLast? != some '/' &&
  !hasDoubleDot bare && !hasDoubleSlash bare

private def arxivUrl? (aidOpt : Option CleanText) : Option NormalizedUrl :=
  match aidOpt with
  | none => none
  | some aid =>
    let stripped := stripArxivPrefix aid
    if stripped.isEmpty || hasDoubleDot stripped.chars ||
       stripped.chars.any isIllegalUrlChar then none
    else
      let cleanId := stripTrailingDotClean stripped
      if cleanId.isEmpty then none
      else
        let full := CleanText.append (ct "https://arxiv.org/abs/") cleanId
        if hDot : endsWithDotChars full.chars = false then
          if hScheme : hasHttpSchemeChars full.chars = true then
            some ⟨full, hDot, hScheme⟩
          else none
        else none

/-- APA 7th §10.7 book, film, or media review in a periodical. -/
def formatReview (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    let trans := translatedTitleText r
    let brackets := stackedBracketsText r.descriptors r.genre
    if !titleTxt.isEmpty then
      let tb := CleanText.concat [trans, brackets]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.plain titleTxt] tbSeg
    else if !brackets.isEmpty then
      let stripped := match h : brackets.chars with
        | ' ' :: rest =>
          ⟨rest, by
            have hc := brackets.clean; rw [h] at hc
            simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc; exact hc.2⟩
        | _ => brackets
      appendTerminalPeriodSegs [.plain stripped]
    else []
  let head := formatAuthorDateHead r suffix titleSegs
  let src := journalSourceBlock r
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ srcPart ++ avail

/-- APA 7th §10.8 preprint: `*Title*. Archive. DOI/URL`, deriving arXiv URL when needed. -/
def formatPreprint (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let effArxivUrl := arxivUrl? r.arxivId
  let repoOpt : Option CleanText :=
    match r.archive with
    | some a => some a
    | none => match r.containerTitle with
      | some c => some c.text
      | none => match r.publisher with
        | some p => some p
        | none => match r.institution with
          | some i => some i
          | none => if effArxivUrl.isSome then some (ct "arXiv") else none
  let repoPart := publisherSegs r repoOpt
  let effUrl := match r.url with
    | some u => some u
    | none => effArxivUrl
  let avail := availabilitySegments r.doi effUrl r.accessedDate r.isDynamicWeb
  head ++ repoPart ++ avail

/-- APA 7th §10.8 unpublished manuscript: `*Title* [Unpublished manuscript]. Department, University.` -/
def formatManuscript (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat
        [translatedTitleText r,
         stackedBracketsText r.descriptors r.genre (some (ct "Unpublished manuscript"))]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let pubOpt := match r.institution with | some i => some i | none => r.publisher
  let pubPart := publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ pubPart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && r.genre.isNone && r.descriptors.isEmpty then
    [missingDiag "MISSING_TITLE" "Required review, preprint, or manuscript title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Preprints
