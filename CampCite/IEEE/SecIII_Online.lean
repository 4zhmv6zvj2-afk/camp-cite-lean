import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon

namespace CampCite.IEEE.SecIII_Online

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def displayDoiIEEE (useDoiUrl : Bool) (u : NormalizedUrl) : CleanText :=
  if useDoiUrl then u.raw
  else
    let low := u.raw.chars.map Title.asciiToLower
    let dropN :=
      match stripDoiPrefixChars low with
      | some rest => low.length - rest.length
      | none => if listHasPrefix low "doi:".toList then 4 else 0
    if dropN == 0 then u.raw
    else ⟨u.raw.chars.drop dropN, isCleanChars_drop dropN u.raw.chars u.raw.clean⟩

def appendOnlineTail (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let accOpt := r.accessedDate.bind fun d =>
    if d.isValid then some (formatAccessedDateIEEE d) else none
  let doiOpt := r.doi.map (displayDoiIEEE r.useDoiUrl)
  let urlOpt := r.url.map (fun u => u.raw)
  match accOpt, doiOpt, urlOpt with
  | some acc, some d, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear
        [ct "Accessed: ", acc, ct ". doi: ", d, ct ". [Online]. Available: ", u])]
  | some acc, none, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "Accessed: ", acc, ct ". [Online]. Available: ", u])]
  | some acc, some d, none =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "Accessed: ", acc, ct ". doi: ", d, ct "."])]
  | none, some d, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "doi: ", d, ct ". [Online]. Available: ", u])]
  | none, some d, none =>
    let doiSeg := IEEESegment.plain (concatCleanLinear [ct "doi: ", d, ct "."])
    if endsWithTerminalPunct segs then appendSpaceSegs segs [doiSeg]
    else appendCommaSegs segs [doiSeg]
  | none, none, some u =>
    appendPeriodSegs segs [.plain (CleanText.append (ct "[Online]. Available: ") u)]
  | some acc, none, none =>
    appendPeriodSegs segs [.plain (concatCleanLinear [ct "Accessed: ", acc, ct "."])]
  | none, none, none =>
    ensureTerminalPeriod segs

end CampCite.IEEE.SecIII_Online
