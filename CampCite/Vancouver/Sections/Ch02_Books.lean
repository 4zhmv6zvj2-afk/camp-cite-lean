import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch02_Books

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

private def appendBookTail (s0 : CleanText) (r : VancouverRecord) (includeCited : Bool) : CleanText :=
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendOptPeriod s1 (formatTranslatorsVancouver false r.translators)
  let s3 := appendPeriod s2 (formatPublicationBlock r none r.institution includeCited)
  let s4 := appendOptPeriod s3 (formatOptBookPagesVancouver r.locator)
  let s5 := appendSeriesAndExtent s4 r
  appendIdentifiersTail s5 r

def formatBook (r : VancouverRecord) : CleanText :=
  let lead :=
    let auth := joinContributorsVancouver r.hasEtAl r.creators
    if !auth.isEmpty then auth
    else (formatEditorsVancouver r.hasEtAl r.editors).getD CleanText.empty
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod lead title
  let s1 :=
    if !r.creators.isEmpty then appendOptPeriod s0 (formatEditorsVancouver false r.editors)
    else s0
  appendBookTail s1 r false

def formatEditedBook (r : VancouverRecord) : CleanText :=
  let edLead := (formatEditorsVancouver r.hasEtAl r.editors).getD
    ((formatEditorsVancouver r.hasEtAl r.creators).getD CleanText.empty)
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod edLead title
  appendBookTail s0 r false

def formatBookChapter (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let chapTitle := formatTitleWithMedium r none
  let s0 := appendPeriod auth chapTitle
  let edPart := formatEditorsVancouver false r.editors
  let bookTitle := match r.containerTitle with
    | some c =>
      let bt := stripStrayTrailingPeriod c.text
      match r.medium.bind bracketTag? with
      | some tag => appendSpace bt tag
      | none => bt
    | none => CleanText.empty
  let inHead := match edPart with
    | some ed => appendPeriod (CleanText.append (ct "In: ") ed) bookTitle
    | none => if bookTitle.isEmpty then CleanText.empty else CleanText.append (ct "In: ") bookTitle
  let s1 := appendPeriod s0 inHead
  appendBookTail s1 r false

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
