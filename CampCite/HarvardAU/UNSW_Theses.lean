import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Theses

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatThesis (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let thesisType := (r.genre.map stripStrayTrailingPeriod).bind
    (fun g => if g.isEmpty then none else some g) |>.getD (ct "PhD thesis")
  let s2 := addCommaPlain s1 (some thesisType)
  let inst := r.institution.orElse (fun _ => r.publisher)
  let s3 := appendPublisherPlace s2 inst r.publisherPlace
  let archOpt := r.archive.bind fun a =>
    let t := stripStrayTrailingPeriod a
    if t.isEmpty then none else some t
  let accessedOpt := r.accessedDate.bind fun d =>
    if d.isValid then some (formatAccessedDateAU d) else none
  let s4 :=
    match archOpt with
    | some arch =>
      if r.doi.isNone && r.url.isNone then
        match accessedOpt with
        | some acc => addCommaPlain s3 (some (CleanText.concat [ct "accessed ", acc, ct " from ", arch]))
        | none => addCommaPlain s3 (some arch)
      else appendOnlineTail s3 r
    | none => appendOnlineTail s3 r
  ensureTerminalPeriod s4

def diagnoseThesis (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required thesis title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Theses
