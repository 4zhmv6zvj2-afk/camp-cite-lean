import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_AGPS6_Conferences

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

def formatConferencePublished (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let procTitle : CleanText := match r.containerTitle with
    | some c => renderContainerTitleMaximal r.containerPreserveCase c
    | none => CleanText.empty
  let edNamesOpt := joinNaturalContributorsUNSW r.editors
  let s2 :=
    if !procTitle.isEmpty || edNamesOpt.isSome then
      let inSegs : List UNSWSegment :=
        match edNamesOpt with
        | some edNames =>
          let lbl := if r.editors.length == 1 then ct "ed." else ct "eds"
          let lead := CleanText.concat [ct "in ", edNames, ct " (", lbl, ct ")"]
          if procTitle.isEmpty then [.plain lead]
          else [.plain (CleanText.append lead (ct ", ")), .italic procTitle]
        | none =>
          [.plain (ct "in "), .italic procTitle]
      appendCommaSegs s1 inSegs
    else s1
  let pub := r.publisher.orElse (fun _ => r.institution)
  let place := r.publisherPlace.orElse (fun _ => r.conferenceLocation)
  let s3 := appendPublisherPlace s2 pub place
  let s4 := addCommaPlain s3 (formatOptLocatorUNSW r.locator)
  finishEntry s4 r

def diagnoseConferencePublished (r : HarvardAURecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required conference paper title is missing." r.id]
    else []
  let dProc :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required conference proceedings title is missing." r.id]
    else []
  dTitle ++ dProc

end CampCite.HarvardAU.Fallback_AGPS6_Conferences
