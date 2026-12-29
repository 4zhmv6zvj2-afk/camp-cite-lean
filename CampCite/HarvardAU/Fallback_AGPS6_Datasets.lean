import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_AGPS6_Datasets

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatDataset (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := addCommaPlain s1 (r.version.bind formatVersionUNSW?)
  let idOpt := (r.archiveId.orElse (fun _ => r.reportNumber)).bind fun x =>
    let t := stripStrayTrailingPeriod x
    if t.isEmpty then none else some t
  let s3 := addCommaPlain s2 idOpt
  let genreClean := (r.genre.bind fun g =>
    let t := stripStrayTrailingPeriod (stripBracketsClean (stripStrayTrailingPeriod g))
    if t.isEmpty then none else some t).getD (ct "dataset")
  let s4 := addCommaPlain s3 (some genreClean)
  let repo := r.archive.orElse (fun _ => r.publisher.orElse (fun _ => r.institution))
  let s5 := appendPublisherPlace s4 repo r.publisherPlace
  finishEntry s5 r

def diagnoseDataset (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required dataset title is missing." r.id]
  else []

end CampCite.HarvardAU.Fallback_AGPS6_Datasets
