import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch02_Books

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatBook (r : VancouverRecord) : CleanText :=
  formatBookCommon r false

def formatEditedBook (r : VancouverRecord) : CleanText :=
  let edLead := (formatEditorsVancouver r.hasEtAl r.editors).getD
    ((formatEditorsVancouver r.hasEtAl r.creators).getD CleanText.empty)
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod edLead title
  appendBookTail s0 r false

def formatBookChapter (r : VancouverRecord) : CleanText :=
  formatBookChapterCommon r false

def diagnoseBook (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Book record requires a non-empty title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.institution.isNone && r.url.isNone then
      [missingDiag "MISSING_PUBLISHER" "Book record is missing a publisher." r.id .warning]
    else []
  titleDiag ++ pubDiag

def diagnoseEditedBook (r : VancouverRecord) : List Diagnostic :=
  let edDiag :=
    if r.editors.isEmpty && r.creators.isEmpty then
      [missingDiag "MISSING_EDITOR" "Edited book record requires at least one editor." r.id]
    else []
  edDiag ++ diagnoseBook r

def diagnoseBookChapter (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Book chapter record requires a non-empty chapter title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Book chapter record requires a non-empty book title." r.id]
    else []
  titleDiag ++ contDiag

end CampCite.Vancouver.Sections.Ch02_Books
