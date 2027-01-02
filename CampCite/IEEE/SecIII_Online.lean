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

def bracketMedium? (m : CleanText) : Option CleanText :=
  let trimmed := stripStrayTrailingPeriod m
  let cs0 := match trimmed.chars with
    | '[' :: rest => rest
    | cs => cs
  let cs1 := match cs0.reverse with
    | ']' :: revRest => revRest.reverse
    | _ => cs0
  match CleanText.ofChars? cs1 with
  | some inner =>
    let cleanInner := stripStrayTrailingPeriod inner
    if cleanInner.isEmpty then none
    else some (concatCleanLinear [ct "[", cleanInner, ct "]"])
  | none => none

def bracketMedium (m : CleanText) : CleanText :=
  (bracketMedium? m).getD (ct "[Online]")

def appendAvailabilityTail (segs : List IEEESegment) (r : IEEERecord)
    (availTarget : Option CleanText) (mediumLabel : CleanText)
    (periodBeforeBracket : Bool) : List IEEESegment :=
  let accOpt := r.accessedDate.bind fun d =>
    if d.isValid then some (formatAccessedDateIEEE d) else none
  let doiOpt := r.doi.map (displayDoiIEEE r.useDoiUrl)
  let tag := bracketMedium mediumLabel
  match accOpt, doiOpt, availTarget with
  | some acc, some d, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear
        [ct "Accessed: ", acc, ct ". doi: ", d, ct ". ", tag, ct ". Available: ", u])]
  | some acc, none, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "Accessed: ", acc, ct ". ", tag, ct ". Available: ", u])]
  | some acc, some d, none =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "Accessed: ", acc, ct ". doi: ", d, ct "."])]
  | none, some d, some u =>
    appendPeriodSegs segs
      [.plain (concatCleanLinear [ct "doi: ", d, ct ". ", tag, ct ". Available: ", u])]
  | none, some d, none =>
    let doiSeg := IEEESegment.plain (concatCleanLinear [ct "doi: ", d, ct "."])
    if endsWithTerminalPunct segs then appendSpaceSegs segs [doiSeg]
    else appendCommaSegs segs [doiSeg]
  | none, none, some u =>
    let availSeg := IEEESegment.plain (concatCleanLinear [tag, ct ". Available: ", u])
    if periodBeforeBracket then appendPeriodSegs segs [availSeg]
    else appendSpaceSegs segs [availSeg]
  | some acc, none, none =>
    appendPeriodSegs segs [.plain (concatCleanLinear [ct "Accessed: ", acc, ct "."])]
  | none, none, none =>
    ensureTerminalPeriod segs

def appendOnlineTailWithMedium (segs : List IEEESegment) (r : IEEERecord)
    (mediumLabel : CleanText) (periodBeforeBracket : Bool) : List IEEESegment :=
  appendAvailabilityTail segs r (r.url.map (fun u => u.raw)) mediumLabel periodBeforeBracket

def appendOnlineTail (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  appendOnlineTailWithMedium segs r (ct "Online") true

end CampCite.IEEE.SecIII_Online
