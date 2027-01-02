import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch07_Patents

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatPatent (r : VancouverRecord) : CleanText :=
  let invOpt := formatRoleContributorsVancouver r.hasEtAl (ct "inventor") (ct "inventors") r.creators
  let assigneeOpt := (r.institution <|> r.publisher).map fun a =>
    CleanText.append (stripStrayTrailingPeriod a) (ct ", assignee")
  let lead := match invOpt, assigneeOpt with
    | some inv, some asg => appendSemicolon inv asg
    | some inv, none => inv
    | none, some asg => asg
    | none, none => CleanText.empty
  let title := formatTitleWithMedium r r.medium
  let s0 := appendPeriod lead title
  let patSpec := match r.patentCountry, r.patentNumber with
    | some ctry, some num =>
      concatCleanLinear [stripStrayTrailingPeriod ctry, ct " patent ", stripStrayTrailingPeriod num]
    | none, some num => CleanText.append (ct "patent ") (stripStrayTrailingPeriod num)
    | some ctry, none => CleanText.append (stripStrayTrailingPeriod ctry) (ct " patent")
    | none, none => CleanText.empty
  let s1 := appendPeriod s0 patSpec
  let dateTxt := formatDateStatusVancouver r.date
  let s2 := appendPeriod s1 dateTxt
  appendIdentifiersTail s2 r

def diagnosePatent (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Patent record requires a non-empty title." r.id]
    else []
  let numDiag :=
    if r.patentNumber.isNone then
      [missingDiag "MISSING_PATENT_NUMBER" "Patent record requires a patent number." r.id]
    else []
  titleDiag ++ numDiag

end CampCite.Vancouver.Sections.Ch07_Patents
