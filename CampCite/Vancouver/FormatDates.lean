import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText

namespace CampCite.Vancouver.FormatDates

open CampCite.Core
open CampCite.Vancouver.FormatText

/-- NLM Citing Medicine 2nd ed.: 3-letter undotted English month abbreviations. -/
def monthAbbrevVancouver (m : Nat) : CleanText :=
  match m with
  | 1 => ct "Jan"
  | 2 => ct "Feb"
  | 3 => ct "Mar"
  | 4 => ct "Apr"
  | 5 => ct "May"
  | 6 => ct "Jun"
  | 7 => ct "Jul"
  | 8 => ct "Aug"
  | 9 => ct "Sep"
  | 10 => ct "Oct"
  | 11 => ct "Nov"
  | 12 => ct "Dec"
  | _ => CleanText.empty

private def formatStartYear (d : PartialDate) : CleanText :=
  let y := CleanText.ofNat d.year
  if d.circa then CleanText.append (ct "c") y else y

private def formatYearRange (d : PartialDate) : CleanText :=
  let sy := formatStartYear d
  match d.endYear with
  | none => sy
  | some ey =>
    if ey == d.year then sy
    else concatCleanLinear [sy, ct "-", CleanText.ofNat ey]

def formatPartialDateVancouver (d : PartialDate) : CleanText :=
  let sy := formatStartYear d
  match d.month with
  | none =>
    match d.season with
    | some s =>
      let st := stripStrayTrailingPeriod s
      if st.isEmpty then formatYearRange d
      else concatCleanLinear [formatYearRange d, ct " ", st]
    | none => formatYearRange d
  | some m =>
    let mn := monthAbbrevVancouver m
    if mn.isEmpty then formatYearRange d
    else
      let crossYear := match d.endYear with
        | some ey => ey != d.year
        | none => false
      let endMnOpt := d.endMonth.bind fun em =>
        let emn := monthAbbrevVancouver em
        if emn.isEmpty || (!crossYear && em == m) then none else some emn
      if crossYear then
        let startPart := match d.day with
          | some day =>
            if 1 <= day && day <= 31 then
              concatCleanLinear [sy, ct " ", mn, ct " ", CleanText.ofNat day]
            else concatCleanLinear [sy, ct " ", mn]
          | none => concatCleanLinear [sy, ct " ", mn]
        let eyTxt := CleanText.ofNat (d.endYear.getD d.year)
        let endPart := match endMnOpt with
          | some emn =>
            match d.endDay with
            | some ed =>
              if 1 <= ed && ed <= 31 then
                concatCleanLinear [eyTxt, ct " ", emn, ct " ", CleanText.ofNat ed]
              else concatCleanLinear [eyTxt, ct " ", emn]
            | none => concatCleanLinear [eyTxt, ct " ", emn]
          | none => eyTxt
        concatCleanLinear [startPart, ct "-", endPart]
      else
        match d.day with
        | some day =>
          if 1 <= day && day <= 31 then
            match endMnOpt with
            | some emn =>
              match d.endDay with
              | some ed =>
                if 1 <= ed && ed <= 31 then
                  concatCleanLinear
                    [sy, ct " ", mn, ct " ", CleanText.ofNat day, ct "-",
                     emn, ct " ", CleanText.ofNat ed]
                else concatCleanLinear [sy, ct " ", mn, ct " ", CleanText.ofNat day, ct "-", emn]
              | none => concatCleanLinear [sy, ct " ", mn, ct " ", CleanText.ofNat day, ct "-", emn]
            | none =>
              match d.endDay with
              | some ed =>
                if 1 <= ed && ed <= 31 && ed != day then
                  concatCleanLinear
                    [sy, ct " ", mn, ct " ", CleanText.ofNat day, ct "-", CleanText.ofNat ed]
                else concatCleanLinear [sy, ct " ", mn, ct " ", CleanText.ofNat day]
              | none => concatCleanLinear [sy, ct " ", mn, ct " ", CleanText.ofNat day]
          else concatCleanLinear [sy, ct " ", mn]
        | none =>
          match endMnOpt with
          | some emn => concatCleanLinear [sy, ct " ", mn, ct "-", emn]
          | none => concatCleanLinear [sy, ct " ", mn]

def formatDateStatusVancouver : DateStatus → CleanText
  | .published d => formatPartialDateVancouver d
  | .advanceOnline d => formatPartialDateVancouver d
  | .inPress | .forthcoming => ct "Forthcoming"
  | .noDate => ct "[date unknown]"

def formatCitedBracketVancouver (updatedOpt accessedOpt : Option PartialDate) : Option CleanText :=
  let upd := updatedOpt.bind fun d =>
    if d.isValid then some (CleanText.append (ct "updated ") (formatPartialDateVancouver d)) else none
  let acc := accessedOpt.bind fun d =>
    if d.isValid then some (CleanText.append (ct "cited ") (formatPartialDateVancouver d)) else none
  match upd, acc with
  | some u, some a => some (concatCleanLinear [ct "[", u, ct "; ", a, ct "]"])
  | some u, none => some (concatCleanLinear [ct "[", u, ct "]"])
  | none, some a => some (concatCleanLinear [ct "[", a, ct "]"])
  | none, none => none

end CampCite.Vancouver.FormatDates
