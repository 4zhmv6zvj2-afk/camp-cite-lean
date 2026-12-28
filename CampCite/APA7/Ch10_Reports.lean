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

private def stripNoPrefix (t : CleanText) : CleanText :=
  let cs := t.chars
  let low := cs.map Title.asciiToLower
  let dropCount : Nat :=
    if listHasPrefix low "number ".toList then 7
    else if listHasPrefix low "no. ".toList then 4
    else if listHasPrefix low "no ".toList then 3
    else if listHasPrefix low "no.".toList then 3
    else 0
  if dropCount == 0 then t
  else
    let rest := (cs.drop dropCount).dropWhile (fun c => c == ' ')
    match CleanText.ofChars? rest with
    | some r => if r.isEmpty then t else r
    | none => t

private def titleCaseClean (t : CleanText) : CleanText :=
  renderContainerTitle false { text := t }

private def reportIdentifier (r : APARecord) : Option CleanText :=
  let trGroup : Option CleanText :=
    let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
    if names.isEmpty then none
    else some (CleanText.append (joinNaturalNamesAPA names) (ct ", Trans."))
  let repGroup : Option CleanText :=
    match r.reportNumber with
    | none => none
    | some rn =>
      if reportFullPrefixes.any (fun p => hasWordPrefix rn.chars p) then some rn
      else
        let numClean := stripNoPrefix rn
        match r.genre with
        | some g => some (CleanText.concat [titleCaseClean g, ct " No. ", numClean])
        | none => some (CleanText.append (ct "Report No. ") numClean)
  let volOpt := if r.volumeTitle.isSome then none else r.volume.map formatBookVolume
  let seriesOpt := r.collectionTitle.map stripTrailingDotClean
  let monoParts := [r.edition, volOpt, seriesOpt].filterMap id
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
      let parenSeg : List APASegment := match reportIdentifier r with
        | some idTxt => [.plain (CleanText.concat [ct " (", idTxt, ct ")"])]
        | none => []
      let brackets :=
        if r.reportNumber.isSome then stackedBracketsText r.descriptors none
        else stackedBracketsText r.descriptors r.genre
      let tb := CleanText.concat [translatedTitleText r, brackets]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      appendTerminalPeriodSegs ([.italic titleTxt] ++ parenSeg ++ tbSeg)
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
    match r.partLabel with
    | some p => some p
    | none => match r.reportNumber with
      | some rn => some rn
      | none => r.archiveId
  let parenParts := [stdCode, r.edition, r.version.map formatVersionAPA].filterMap id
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
      appendTerminalPeriodSegs ([.italic titleTxt] ++ transSeg ++ parenSeg ++ brSeg)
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
      appendTerminalPeriodSegs ([.italic titleTxt] ++ tbSeg)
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
