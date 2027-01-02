import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText

namespace CampCite.Chicago18.FormatDates

open CampCite.Core
open CampCite.Chicago18.FormatText

def monthFullChicago (m : Nat) : CleanText :=
  PartialDate.monthNameClean m

def formatYearRangeChicago (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  match d.endYear with
  | none => startTxt
  | some ey =>
    if ey == d.year then startTxt
    else concatCleanLinear [startTxt, enDashClean, CleanText.ofNat ey]

private def appendSuffixClean (base : CleanText) (isPhrase : Bool) (suf : Option Char) : CleanText :=
  match suf with
  | none => base
  | some ch =>
    if isPhrase then
      if h : isCleanChars [' ', ch] = true then CleanText.append base ⟨[' ', ch], h⟩
      else base
    else
      if h : isCleanChars [ch] = true then CleanText.append base ⟨[ch], h⟩
      else base

def formatPartialDateChicago (d : PartialDate) (suffix : Option Char := none) : CleanText :=
  let yr := appendSuffixClean (formatYearRangeChicago d) false suffix
  let base := match d.month with
    | some m =>
      let mn := monthFullChicago m
      if mn.isEmpty then yr
      else
        let endMnOpt := d.endMonth.bind fun em =>
          if em != m then
            let emn := monthFullChicago em
            if emn.isEmpty then none else some emn
          else none
        match d.day with
        | some day =>
          if 1 <= day && day <= 31 then
            match endMnOpt with
            | some emn =>
              match d.endDay with
              | some ed =>
                if 1 <= ed && ed <= 31 then
                  concatCleanLinear
                    [mn, ct " ", CleanText.ofNat day, enDashClean, emn, ct " ",
                     CleanText.ofNat ed, ct ", ", yr]
                else
                  concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, emn, ct ", ", yr]
              | none =>
                concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, emn, ct ", ", yr]
            | none =>
              match d.endDay with
              | some ed =>
                if 1 <= ed && ed <= 31 && ed != day then
                  concatCleanLinear
                    [mn, ct " ", CleanText.ofNat day, enDashClean, CleanText.ofNat ed, ct ", ", yr]
                else
                  concatCleanLinear [mn, ct " ", CleanText.ofNat day, ct ", ", yr]
              | none =>
                concatCleanLinear [mn, ct " ", CleanText.ofNat day, ct ", ", yr]
          else concatCleanLinear [mn, ct " ", yr]
        | none =>
          match endMnOpt with
          | some emn => concatCleanLinear [mn, enDashClean, emn, ct " ", yr]
          | none => concatCleanLinear [mn, ct " ", yr]
    | none =>
      match Core.FormatNormalize.optTrimNonBlank d.season with
      | some s => concatCleanLinear [capitalizeFirstAsciiClean s, ct " ", yr]
      | none => yr
  if d.circa then CleanText.append (ct "ca. ") base else base

def formatMonthDayOnly? (d : PartialDate) : Option CleanText :=
  match d.month with
  | some m =>
    let mn := monthFullChicago m
    if mn.isEmpty then none
    else
      let endMnOpt := d.endMonth.bind fun em =>
        if em != m then
          let emn := monthFullChicago em
          if emn.isEmpty then none else some emn
        else none
      match d.day with
      | some day =>
        if 1 <= day && day <= 31 then
          match endMnOpt with
          | some emn =>
            match d.endDay with
            | some ed =>
              if 1 <= ed && ed <= 31 then
                some (concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, emn, ct " ", CleanText.ofNat ed])
              else some (concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, emn])
            | none => some (concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, emn])
          | none =>
            match d.endDay with
            | some ed =>
              if 1 <= ed && ed <= 31 && ed != day then
                some (concatCleanLinear [mn, ct " ", CleanText.ofNat day, enDashClean, CleanText.ofNat ed])
              else some (concatCleanLinear [mn, ct " ", CleanText.ofNat day])
            | none => some (concatCleanLinear [mn, ct " ", CleanText.ofNat day])
        else some mn
      | none =>
        match endMnOpt with
        | some emn => some (concatCleanLinear [mn, enDashClean, emn])
        | none => some mn
  | none =>
    (Core.FormatNormalize.optTrimNonBlank d.season).map capitalizeFirstAsciiClean

def formatMonthDayOfStatus? : DateStatus → Option CleanText
  | .published d | .advanceOnline d => formatMonthDayOnly? d
  | _ => none

def formatYearStatusChicago (ds : DateStatus) (suffix : Option Char := none) : CleanText :=
  match ds with
  | .published d | .advanceOnline d =>
    let base := appendSuffixClean (formatYearRangeChicago d) false suffix
    if d.circa then CleanText.append (ct "ca. ") base else base
  | .forthcoming => appendSuffixClean (ct "forthcoming") true suffix
  | .inPress => appendSuffixClean (ct "in press") true suffix
  | .noDate => appendSuffixClean (ct "n.d.") true suffix

def formatFullDateStatusChicago (ds : DateStatus) (suffix : Option Char := none) : CleanText :=
  match ds with
  | .published d | .advanceOnline d => formatPartialDateChicago d suffix
  | .forthcoming => appendSuffixClean (ct "forthcoming") true suffix
  | .inPress => appendSuffixClean (ct "in press") true suffix
  | .noDate => appendSuffixClean (ct "n.d.") true suffix

/-- CMOS 18th §14.74: suppress journal month/season when both volume and issue are present. -/
def formatJournalDateChicago (volAndIssue : Bool) (ds : DateStatus)
    (suffix : Option Char := none) : CleanText :=
  if volAndIssue then formatYearStatusChicago ds suffix
  else formatFullDateStatusChicago ds suffix

def formatAccessedNote (d : PartialDate) : CleanText :=
  CleanText.append (ct "accessed ") (formatPartialDateChicago d)

def formatAccessedBib (d : PartialDate) : CleanText :=
  CleanText.append (ct "Accessed ") (formatPartialDateChicago d)

def formatAdYearWithOriginal (ds : DateStatus) (orig : Option PartialDate)
    (suffix : Option Char := none) : CleanText :=
  let base := formatYearStatusChicago ds suffix
  match orig with
  | none => base
  | some od =>
    concatCleanLinear [ct "[", formatYearRangeChicago od, ct "] ", base]

end CampCite.Chicago18.FormatDates
