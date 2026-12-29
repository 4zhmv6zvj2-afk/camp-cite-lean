import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Reports

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def reportLabeledWords : List (List Char) :=
  ["report", "technical", "working", "policy", "discussion", "briefing",
   "research", "publication", "brief", "issue", "number", "paper",
   "series", "abs", "aihw", "occasional", "background", "information",
   "monograph", "issn", "isbn"].map String.toList

private def isWordBoundaryNext : List Char → Bool
  | [] => true
  | c :: _ => !isAsciiAlpha c && !isAsciiDigit c

private def isWordBoundaryAfterDot : List Char → Bool
  | [] => true
  | c :: _ => !isAsciiAlpha c

private def hasCatNoPrefix (low : List Char) : Bool :=
  if listHasPrefix low "cat".toList then
    let afterCat := match low.drop 3 with
      | '.' :: rest => rest
      | rest => rest
    let afterSp := afterCat.dropWhile isUnicodeWhitespace
    if listHasPrefix afterSp "no".toList then
      match afterSp.drop 2 with
      | '.' :: rest => isWordBoundaryAfterDot rest
      | rest => isWordBoundaryNext rest
    else false
  else false

private def hasNoPrefix (low : List Char) : Bool :=
  if listHasPrefix low "no".toList then
    match low.drop 2 with
    | '.' :: rest => isWordBoundaryAfterDot rest
    | rest => isWordBoundaryNext rest
  else false

private def isReportNumberLabeled (t : CleanText) : Bool :=
  let low := t.chars.map Title.asciiToLower
  hasCatNoPrefix low || hasNoPrefix low ||
  reportLabeledWords.any fun w =>
    listHasPrefix low w && isWordBoundaryNext (low.drop w.length)

def formatReportNumberUNSW? (r : HarvardAURecord) : Option CleanText :=
  r.reportNumber.bind fun raw0 =>
    let raw := stripStrayTrailingPeriod raw0
    if raw.isEmpty then none
    else if isReportNumberLabeled raw then some raw
    else match cleanGenre? r.genre with
      | some g => some (CleanText.concat [g, ct " ", raw])
      | none => some (CleanText.append (ct "Report No. ") raw)

private def lowerGenreWord (w : CleanText) : CleanText :=
  let uppers := w.chars.filter isAsciiUpper
  if uppers.length >= 2 then w else Title.lowerClean w

private def lowerGenreLabel (g : CleanText) : CleanText :=
  CleanText.intercalate (ct " ") ((splitWordsClean g).map lowerGenreWord)

def formatReport (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := addCommaPlain s1 (r.partLabel.map stripStrayTrailingPeriod)
  let s3 := match formatReportNumberUNSW? r with
    | some rn => addCommaPlain s2 (some rn)
    | none => addCommaPlain s2 ((cleanGenre? r.genre).map lowerGenreLabel)
  let pub := r.publisher.orElse (fun _ => r.institution)
  let s4 := appendPublisherPlace s3 pub r.publisherPlace
  finishEntry s4 r

def diagnoseReport (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required report title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Reports
