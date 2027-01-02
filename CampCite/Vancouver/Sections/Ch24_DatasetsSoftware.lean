import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch24_DatasetsSoftware

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

private def formatVersion? (opt : Option CleanText) : Option CleanText :=
  opt.bind fun v =>
    let clean := stripStrayTrailingPeriod v
    if clean.isEmpty then none
    else
      let low := clean.chars.map Title.asciiToLower
      if listHasPrefix low "version ".toList || listHasPrefix low "ver.".toList ||
         listHasPrefix low "v.".toList || listHasPrefix low "v ".toList then
        some clean
      else some (CleanText.append (ct "Version ") clean)

private def formatDigitalResource (r : VancouverRecord) (defaultTag : CleanText) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let tag := r.medium <|> some defaultTag
  let title := formatTitleWithMedium r tag
  let s0 := appendPeriod auth title
  let s1 := appendOptPeriod s0 (formatVersion? r.version)
  let pubFallback := r.repository <|> r.institution
  let s2 := appendPeriod s1 (formatPublicationBlock r none pubFallback true)
  let s3 := appendSeriesAndExtent s2 r
  appendIdentifiersTail s3 r

def formatDataset (r : VancouverRecord) : CleanText :=
  formatDigitalResource r (ct "dataset")

def formatSoftware (r : VancouverRecord) : CleanText :=
  formatDigitalResource r (ct "software")

def diagnoseDataset (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Dataset record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Dataset record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ urlDiag

def diagnoseSoftware (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Software record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Software record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ urlDiag

end CampCite.Vancouver.Sections.Ch24_DatasetsSoftware
