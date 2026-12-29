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
  let thesisType := cleanGenre r.genre (ct "PhD thesis")
  let s2 := addCommaPlain s1 (some thesisType)
  let inst := r.institution.orElse (fun _ => r.publisher)
  let s3 := appendPublisherPlace s2 inst r.publisherPlace
  ensureTerminalPeriod (appendArchiveOrOnlineTail s3 r)

def diagnoseThesis (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required thesis title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Theses
