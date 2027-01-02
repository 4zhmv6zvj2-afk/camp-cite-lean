import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch22_OnlineBooks

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

private def appendOnlineBookTail (s0 : CleanText) (r : VancouverRecord) : CleanText :=
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendOptPeriod s1 (formatTranslatorsVancouver false r.translators)
  let s3 := appendPeriod s2 (formatPublicationBlock r none r.institution true)
  let s4 := appendOptPeriod s3 (formatOptBookPagesVancouver r.locator)
  let s5 := appendSeriesAndExtent s4 r
  appendIdentifiersTail s5 r

def formatOnlineBook (r : VancouverRecord) : CleanText :=
  let lead :=
    let auth := joinContributorsVancouver r.hasEtAl r.creators
    if !auth.isEmpty then auth
    else (formatEditorsVancouver r.hasEtAl r.editors).getD CleanText.empty
  let title := formatTitleWithMedium r (r.medium <|> some (ct "Internet"))
  let s0 := appendPeriod lead title
  let s1 :=
    if !r.creators.isEmpty then appendOptPeriod s0 (formatEditorsVancouver false r.editors)
    else s0
  appendOnlineBookTail s1 r

def formatOnlineBookChapter (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let chapTitle := formatTitleWithMedium r none
  let s0 := appendPeriod auth chapTitle
  let edPart := formatEditorsVancouver false r.editors
  let bookTitle := match r.containerTitle with
    | some c =>
      let bt := stripStrayTrailingPeriod c.text
      match (r.medium <|> some (ct "Internet")).bind bracketTag? with
      | some tag => appendSpace bt tag
      | none => bt
    | none => CleanText.empty
  let inHead := match edPart with
    | some ed => appendPeriod (CleanText.append (ct "In: ") ed) bookTitle
    | none => if bookTitle.isEmpty then CleanText.empty else CleanText.append (ct "In: ") bookTitle
  let s1 := appendPeriod s0 inHead
  appendOnlineBookTail s1 r

def diagnoseOnlineBook (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Online book record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online book record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ urlDiag

def diagnoseOnlineBookChapter (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Online book chapter record requires a non-empty chapter title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Online book chapter record requires a non-empty book title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online book chapter record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ contDiag ++ urlDiag

end CampCite.Vancouver.Sections.Ch22_OnlineBooks
