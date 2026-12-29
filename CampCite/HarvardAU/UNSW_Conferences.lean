import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Conferences

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def stripPresentedAtPrefix : Nat → List Char → List Char
  | 0, cs => cs
  | f + 1, cs =>
    let pref := "paper presented at ".toList
    let lowHead := (cs.take pref.length).map Title.asciiToLower
    if listHasPrefix lowHead pref then
      stripPresentedAtPrefix f ((cs.drop pref.length).dropWhile isUnicodeWhitespace)
    else cs

def formatConferenceUnpublished (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let confOpt := r.conferenceName.bind fun cn =>
    let t := stripStrayTrailingPeriod cn
    match CleanText.ofChars? (stripPresentedAtPrefix (t.chars.length + 1) t.chars) with
    | some stripped =>
      let s := stripStrayTrailingPeriod stripped
      if s.isEmpty then none else some s
    | none => none
  let presDesc : CleanText :=
    match confOpt with
    | some cn =>
      let lowHead := (cn.chars.take 4).map Title.asciiToLower
      let pref :=
        if listHasPrefix lowHead "the ".toList then ct "paper presented at "
        else ct "paper presented at the "
      CleanText.append pref cn
    | none => cleanGenre r.genre (ct "conference paper")
  let s2 := addCommaPlain s1 (some presDesc)
  let instOpt := (r.institution.orElse (fun _ => r.publisher)).map stripStrayTrailingPeriod
  let s3 := addCommaPlain s2 instOpt
  let locOpt := (r.conferenceLocation.orElse (fun _ => r.publisherPlace)).map stripStrayTrailingPeriod
  let s4 := addCommaPlain s3 locOpt
  let confDayMonth :=
    (r.conferenceDate.bind fun d => if d.isValid then formatDayMonthAU d else none).orElse
      (fun _ => formatDayMonthFromDateStatus r.date)
  let s5 := addCommaPlain s4 confDayMonth
  finishEntry s5 r

def diagnoseConferenceUnpublished (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required conference paper title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Conferences
