import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText

namespace CampCite.MLA9.FormatDates

open CampCite.Core
open CampCite.MLA9.FormatText

/-- MLA 9th Appendix 1 month abbreviations: `May`, `June`, `July` unabbreviated; `Sept.` 4 letters + dot. -/
def monthAbbrevMLA (m : Nat) : CleanText :=
  match m with
  | 1 => ct "Jan."
  | 2 => ct "Feb."
  | 3 => ct "Mar."
  | 4 => ct "Apr."
  | 5 => ct "May"
  | 6 => ct "June"
  | 7 => ct "July"
  | 8 => ct "Aug."
  | 9 => ct "Sept."
  | 10 => ct "Oct."
  | 11 => ct "Nov."
  | 12 => ct "Dec."
  | _ => CleanText.empty

private def formatYearRangeMLA (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  match d.endYear with
  | none => startTxt
  | some ey =>
    if ey == d.year then startTxt
    else concatCleanLinear [startTxt, enDashClean, CleanText.ofNat ey]

/-- MLA 9th §5.79: seasons are lowercase in Works Cited dates (`spring 2024`). -/
private def formatSeasonMLA (s : CleanText) : CleanText :=
  Title.lowerClean (Title.trimCollapseClean s)

/-- MLA 9th §5.77: `D Mon. YYYY`, `Mon. YYYY`, `season YYYY`, or `YYYY`. -/
def formatPartialDateMLA (d : PartialDate) : CleanText :=
  let yr := formatYearRangeMLA d
  let base :=
    match d.month with
    | some m =>
      let mn := monthAbbrevMLA m
      if mn.isEmpty then yr
      else
        match d.day with
        | some day =>
          if 1 <= day && day <= 31 then
            match d.endDay with
            | some ed =>
              if 1 <= ed && ed <= 31 && ed != day && d.endMonth.isNone then
                concatCleanLinear [CleanText.ofNat day, enDashClean, CleanText.ofNat ed, ct " ", mn, ct " ", yr]
              else
                concatCleanLinear [CleanText.ofNat day, ct " ", mn, ct " ", yr]
            | none =>
              concatCleanLinear [CleanText.ofNat day, ct " ", mn, ct " ", yr]
          else concatCleanLinear [mn, ct " ", yr]
        | none =>
          match d.endMonth with
          | some em =>
            let emn := monthAbbrevMLA em
            if !emn.isEmpty && em != m then
              concatCleanLinear [mn, enDashClean, emn, ct " ", yr]
            else
              concatCleanLinear [mn, ct " ", yr]
          | none => concatCleanLinear [mn, ct " ", yr]
    | none =>
      match d.season.bind (fun s => Core.FormatNormalize.optTrimNonBlank (some s)) with
      | some s => concatCleanLinear [formatSeasonMLA s, ct " ", yr]
      | none => yr
  if d.circa then CleanText.append (ct "ca. ") base else base

/-- MLA 9th §5.83: omit date element when `.noDate` (never emit `n.d.`). -/
def formatDateStatusMLA : DateStatus → Option CleanText
  | .published d => some (formatPartialDateMLA d)
  | .advanceOnline d => some (formatPartialDateMLA d)
  | .inPress => some (ct "forthcoming")
  | .forthcoming => some (ct "forthcoming")
  | .noDate => none

/-- MLA 9th §5.112: `Accessed D Mon. YYYY.` -/
def formatAccessedMLA (d : PartialDate) : CleanText :=
  concatCleanLinear [ct "Accessed ", formatPartialDateMLA d, ct "."]

def publicationYear? : DateStatus → Option Nat
  | .published d | .advanceOnline d => some d.year
  | _ => none

end CampCite.MLA9.FormatDates
