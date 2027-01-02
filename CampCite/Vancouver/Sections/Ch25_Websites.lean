import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch25_Websites

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatWebsite (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r (r.medium <|> some (ct "Internet"))
  let s0 := appendPeriod auth title
  let s1 := appendPeriod s0 (formatPublicationBlock r none r.institution true)
  let s2 := appendSeriesAndExtent s1 r
  appendIdentifiersTail s2 r

def formatWebsitePart (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let medTag := (r.medium <|> some (ct "Internet")).bind bracketTag?
  let siteTitle := match r.containerTitle with
    | some c =>
      let st := stripStrayTrailingPeriod c.text
      match medTag with
      | some tag => appendSpace st tag
      | none => st
    | none => CleanText.empty
  let s0 := appendPeriod auth siteTitle
  let s1 := appendPeriod s0 (formatPublicationBlock r none r.institution false)
  let partTitle := formatTitleWithMedium r none
  let partWithCited := appendCitedBracket partTitle r appendSemicolon
  let partFull := match r.extent.map stripStrayTrailingPeriod with
    | some ext => if ext.isEmpty then partWithCited else appendSemicolon partWithCited ext
    | none => partWithCited
  let s2 := appendPeriod s1 partFull
  appendIdentifiersTail s2 r

def diagnoseWebsite (r : VancouverRecord) : List Diagnostic :=
  diagnoseKindTitleUrl (ct "Website") false r

def diagnoseWebsitePart (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Website part record requires a non-empty page title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Website part record requires a non-empty website title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone then
      [missingDiag "MISSING_URL" "Website part record is missing a URL." r.id .warning]
    else []
  titleDiag ++ contDiag ++ urlDiag

end CampCite.Vancouver.Sections.Ch25_Websites
