import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch01_Journals

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatJournal (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod auth title
  let journal := match r.containerTitle with
    | some c => stripStrayTrailingPeriod c.text
    | none => CleanText.empty
  let s1 := appendPeriod s0 journal
  let collation := formatJournalCollation r false
  let s2 := appendPeriod s1 collation
  let s3 := match r.note with
    | some n => appendPeriod s2 (stripStrayTrailingPeriod n)
    | none => s2
  appendIdentifiersTail s3 r

def diagnoseJournal (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Journal article record requires a non-empty title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Journal article record requires an abbreviated journal title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Vancouver.Sections.Ch01_Journals
