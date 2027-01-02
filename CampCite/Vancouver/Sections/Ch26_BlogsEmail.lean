import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch26_BlogsEmail

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatBlog (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let medTag := (r.medium <|> some (ct "Internet")).bind bracketTag?
  match r.containerTitle with
  | some c =>
    let postTitle := formatTitleWithMedium r none
    let blogTitle := match medTag with
      | some tag => appendSpace (stripStrayTrailingPeriod c.text) tag
      | none => stripStrayTrailingPeriod c.text
    let s0 := appendPeriod (appendPeriod auth postTitle) blogTitle
    let dateTxt := formatDateStatusVancouver r.date
    let dateFull := match formatCitedBracketVancouver r.updatedDate r.accessedDate with
      | some br => appendSpace dateTxt br
      | none => dateTxt
    let s1 := appendPeriod s0 dateFull
    appendIdentifiersTail s1 r
  | none =>
    let title := formatTitleWithMedium r (r.medium <|> some (ct "Internet"))
    let s0 := appendPeriod auth title
    let s1 := appendPeriod s0 (formatPublicationBlock r none r.institution true)
    appendIdentifiersTail s1 r

def formatEmailList (r : VancouverRecord) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let subjTitle := formatTitleWithMedium r none
  let s0 := appendPeriod auth subjTitle
  let medTag := (r.medium <|> some (ct "Internet")).bind bracketTag?
  let listTitle := match r.containerTitle with
    | some c =>
      let lt := stripStrayTrailingPeriod c.text
      match medTag with
      | some tag => appendSpace lt tag
      | none => lt
    | none => CleanText.empty
  let inList := if listTitle.isEmpty then CleanText.empty else CleanText.append (ct "In: ") listTitle
  let s1 := appendPeriod s0 inList
  let s2 := appendPeriod s1 (formatPublicationBlock r none r.institution true)
  appendIdentifiersTail s2 r

def diagnoseBlog (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Blog record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone then
      [missingDiag "MISSING_URL" "Blog record is missing a URL." r.id .warning]
    else []
  titleDiag ++ urlDiag

def diagnoseEmailList (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Email list record requires a non-empty subject or title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Email list record requires a discussion list or forum name." r.id .warning]
    else []
  titleDiag ++ contDiag

end CampCite.Vancouver.Sections.Ch26_BlogsEmail
