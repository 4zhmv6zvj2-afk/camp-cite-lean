import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch10_Legal

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

def formatLegal (r : VancouverRecord) : CleanText :=
  let title := formatTitleWithMedium r r.medium
  let withCite := match r.legalCitation with
    | some lc =>
      let lcClean := stripStrayTrailingPeriod lc
      if lcClean.isEmpty then title else appendComma title lcClean
    | none => title
  let dateParen := match r.date with
    | .noDate => CleanText.empty
    | ds => concatCleanLinear [ct "(", formatDateStatusVancouver ds, ct ")"]
  let s0 := appendSpace withCite dateParen
  let s1 := match r.note with
    | some n => appendPeriod s0 (stripStrayTrailingPeriod n)
    | none => s0
  appendIdentifiersTail s1 r

def diagnoseLegal (r : VancouverRecord) : List Diagnostic :=
  if r.title.isEmpty && r.legalCitation.isNone then
    [missingDiag "MISSING_TITLE" "Legal record requires a title or legal citation." r.id]
  else []

end CampCite.Vancouver.Sections.Ch10_Legal
