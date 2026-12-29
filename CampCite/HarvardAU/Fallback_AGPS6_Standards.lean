import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_AGPS6_Standards

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatStandard (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let stdCodeOpt :=
    (r.partLabel.orElse (fun _ => r.reportNumber.orElse (fun _ => r.archiveId))).bind fun x =>
      let t := stripStrayTrailingPeriod x
      if t.isEmpty then none else some t
  let s2 := addCommaPlain s1 stdCodeOpt
  let s3 := addCommaPlain s2 (r.edition.bind formatEditionUNSW?)
  let s4 := addCommaPlain s3 (r.version.bind formatVersionUNSW?)
  let pub := r.publisher.orElse (fun _ => r.institution)
  let s5 := appendPublisherPlace s4 pub r.publisherPlace
  finishEntry s5 r

def diagnoseStandard (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required standard title is missing." r.id]
  else []

end CampCite.HarvardAU.Fallback_AGPS6_Standards
