import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_APA_Ch10_Software

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def resolveSoftwareBracket (r : HarvardAURecord) (defaultLabel : CleanText) : CleanText :=
  let fromGenre := r.genre.bind fun g =>
    let t := stripBracketsClean g
    if t.isEmpty then none else some t
  let fromDesc := r.descriptors.head?.bind fun d =>
    let t := stripBracketsClean d
    if t.isEmpty then none else some t
  capitalizeFirstChar (fromGenre.orElse (fun _ => fromDesc) |>.getD defaultLabel)

def formatSoftwareWithDefault (r : HarvardAURecord) (suffix : Option Char)
    (defaultLabel : CleanText) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleVerbatim r
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let lbl := resolveSoftwareBracket r defaultLabel
  let s2 :=
    match r.version.bind formatVersionUNSW? with
    | some ver =>
      if lbl.isEmpty then addCommaPlain s1 (some ver)
      else addCommaPlain s1 (some (CleanText.concat [ver, ct " [", lbl, ct "]"]))
    | none =>
      if lbl.isEmpty then s1
      else appendSpaceSegs s1 [.plain (CleanText.concat [ct "[", lbl, ct "]"])]
  let pub := r.publisher.orElse (fun _ => r.institution)
  let s3 := appendPublisherPlace s2 pub r.publisherPlace
  finishEntry s3 r

def formatSoftware (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  formatSoftwareWithDefault r suffix (ct "Computer software")

def formatMobileApp (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  formatSoftwareWithDefault r suffix (ct "Mobile app")

def diagnoseSoftware (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required software or app title is missing." r.id]
  else []

end CampCite.HarvardAU.Fallback_APA_Ch10_Software
