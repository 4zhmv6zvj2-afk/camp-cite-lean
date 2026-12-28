import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Reports

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

private def reportFullPrefixes : List (List Char) :=
  ["report", "technical", "working", "policy", "publication", "brief", "issue"].map String.toList

private def hasWordPrefix (cs pref : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  if listHasPrefix low pref then
    match low.drop pref.length with
    | [] => true
    | c :: _ => !('a' <= c && c <= 'z')
  else false

private def stripNoPrefixOpt (t : CleanText) : Option CleanText :=
  let cleaned := stripLeadingPrefixes
    (["number ", "no. ", "no ", "no."].map String.toList)
    (Title.trimCollapseClean t) false
  substantiveText? cleaned

private def stripFullReportPrefixOpt (t : CleanText) : Option CleanText :=
  let cleaned := stripLeadingPrefixes
    (["report number ", "report no. ", "report no ", "report no.",
      "technical report no. ", "technical report no ", "technical report no.", "technical report ",
      "working paper no. ", "working paper no ", "working paper no.", "working paper ",
      "policy brief no. ", "policy brief no ", "policy brief no.", "policy brief ",
      "publication number ", "publication no. ", "publication no ", "publication no.",
      "brief no. ", "brief no ", "brief no.", "issue no. ", "issue no ", "issue no.",
      "number ", "no. ", "no ", "no.",
      "technical report", "working paper", "policy brief",
      "report number", "publication number"].map String.toList ++ reportFullPrefixes)
    (Title.trimCollapseClean t) false
  substantiveText? cleaned

private def titleCaseClean (t : CleanText) : CleanText :=
  renderContainerTitle false { text := t }

private def formatReportNumberOpt (r : APARecord) : Option CleanText :=
  match r.reportNumber.bind nonEmptyField? with
  | none => none
  | some rn =>
    if reportFullPrefixes.any (fun p => hasWordPrefix rn.chars p) then
      if (stripFullReportPrefixOpt rn).isSome then some rn else none
    else
      match stripNoPrefixOpt rn with
      | none => none
      | some numClean =>
        match r.genre.bind cleanGenre? with
        | some g => some (CleanText.concat [titleCaseClean g, ct " No. ", numClean])
        | none => some (CleanText.append (ct "Report No. ") numClean)

private def reportIdentifier (r : APARecord) (repGroup : Option CleanText) : Option CleanText :=
  let trGroup : Option CleanText :=
    let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
    if names.isEmpty then none
    else some (CleanText.append (joinNaturalNamesAPA names) (ct ", Trans."))
  let vtOpt := r.volumeTitle.bind fun vt =>
    substantiveText? (renderTextSentence r.volumeTitlePreserveCase vt)
  let volOpt := if vtOpt.isSome then none else r.volume.bind formatBookVolume?
  let edOpt := r.edition.bind formatEditionAPA?
  let seriesOpt := r.collectionTitle.bind fun s => nonEmptyField? (stripTrailingCommasAndDotsClean s)
  let monoParts := [edOpt, volOpt, seriesOpt].filterMap id
  let monoGroup : Option CleanText :=
    if monoParts.isEmpty then none
    else some (CleanText.intercalate (ct ", ") monoParts)
  let groups := [trGroup, repGroup, monoGroup].filterMap id
  if groups.isEmpty then none
  else some (CleanText.intercalate (ct "; ") groups)

/-- APA 7th §10.4 report / gray literature. -/
def formatReport (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let repNumOpt := formatReportNumberOpt r
      let parenSeg : List APASegment := match reportIdentifier r repNumOpt with
        | some idTxt => [.plain (CleanText.concat [ct " (", idTxt, ct ")"])]
        | none => []
      let brackets :=
        if repNumOpt.isSome then stackedBracketsText r.descriptors none
        else stackedBracketsText r.descriptors r.genre
      let tb := CleanText.concat [translatedTitleText r, brackets]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] (parenSeg ++ tbSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let pubOpt := match r.publisher with | some p => some p | none => r.institution
  let pubPart := publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle true
  head ++ pubPart ++ avail ++ orig

/-- APA 7th §10.4 technical standard: verbatim standard code in parentheses, never `Report No.`. -/
def formatStandard (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let stdCode : Option CleanText :=
    match r.partLabel.bind nonEmptyField? with
    | some p => some p
    | none => match r.reportNumber.bind nonEmptyField? with
      | some rn => some rn
      | none => r.archiveId.bind nonEmptyField?
  let edOpt := r.edition.bind formatEditionAPA?
  let verOpt := r.version.bind formatVersionAPA?
  let parenParts := [stdCode, edOpt, verOpt].filterMap id
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let parenSeg : List APASegment :=
        if parenParts.isEmpty then []
        else [.plain (CleanText.concat [ct " (", CleanText.intercalate (ct ", ") parenParts, ct ")"])]
      let brackets := stackedBracketsText r.descriptors r.genre
      let brSeg : List APASegment := if brackets.isEmpty then [] else [.plain brackets]
      titleWithSuffixSegs [.italic titleTxt] (transSeg ++ parenSeg ++ brSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let pubOpt := match r.publisher with | some p => some p | none => r.institution
  let pubPart := publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ pubPart ++ avail

/-- APA 7th §10.4 press release: full date and default `[Press release]` bracket. -/
def formatPressRelease (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat
        [translatedTitleText r, stackedBracketsText r.descriptors r.genre (some (ct "Press release"))]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let pubOpt := match r.publisher with | some p => some p | none => r.institution
  let pubPart := publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ pubPart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required report, standard, or press release title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Reports
