import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Web

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatWebpage (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := addCommaPlain s1 (cleanGenre? r.genre)
  let siteOpt := ((r.containerTitle.map ContainerTitle.text).orElse (fun _ => r.publisher)).bind fun s =>
    let t := stripStrayTrailingPeriod s
    if t.isEmpty then none else some t
  let s3 := match siteOpt with
    | none => s2
    | some site =>
      match soleOrgAuthorName r with
      | some orgName => if sameEntity orgName site then s2 else addCommaPlain s2 (some site)
      | none => addCommaPlain s2 (some site)
  finishEntry s3 r

def diagnoseWebpage (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required webpage title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Web
