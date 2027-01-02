import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch23_OnlineJournals

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatOnlineJournal (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r none
  let s0 := appendPeriod auth title
  let medTag := (r.medium <|> some (ct "Internet")).bind bracketTag?
  let journal := match r.containerTitle with
    | some c =>
      let jt := stripStrayTrailingPeriod c.text
      match medTag with
      | some tag => appendSpace jt tag
      | none => jt
    | none => CleanText.empty
  let s1 := appendPeriod s0 journal
  let collation := formatJournalCollation r true
  let s2 := appendPeriod s1 collation
  let s3 := match r.note with
    | some n => appendPeriod s2 (stripStrayTrailingPeriod n)
    | none => s2
  appendIdentifiersTail s3 r

def diagnoseOnlineJournal (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Online journal article record requires a non-empty title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Online journal article record requires an abbreviated journal title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online journal article record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ contDiag ++ urlDiag

end CampCite.Vancouver.Sections.Ch23_OnlineJournals
