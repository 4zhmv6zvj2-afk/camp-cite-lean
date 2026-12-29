import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_AGPS6_Other

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatOther (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let contOpt := r.containerTitle.bind fun c =>
    let ct1 := renderContainerTitleMaximal r.containerPreserveCase c
    if ct1.isEmpty then none else some ct1
  let hasCont := contOpt.isSome
  let s1 := appendTitleAndYear head r title yearDisp hasCreators (!hasCont) hasCont
  let s2 := addCommaItalic s1 contOpt
  let s2g := addCommaPlain s2 (cleanGenre? r.genre)
  let pub := r.publisher.orElse (fun _ => r.institution)
  let s3 := appendPublisherPlace s2g pub r.publisherPlace
  let s4 := addCommaPlain s3 (formatOptLocatorUNSW r.locator)
  finishEntry s4 r

def diagnoseOther (r : HarvardAURecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required work title is missing." r.id]
    else []
  let dFallback :=
    [missingDiag "GENERIC_FALLBACK_USED"
      "Formatted using the generic AGPS 6th / UNSW fallback because no specific source template matched; verify against the style guide."
      r.id .warning]
  dTitle ++ dFallback

end CampCite.HarvardAU.Fallback_AGPS6_Other
