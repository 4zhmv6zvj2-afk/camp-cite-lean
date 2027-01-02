import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText

namespace CampCite.IEEE.FormatDates

open CampCite.Core
open CampCite.IEEE.FormatText

def monthAbbrevIEEE (m : Nat) : CleanText :=
  match m with
  | 1 => ct "Jan."
  | 2 => ct "Feb."
  | 3 => ct "Mar."
  | 4 => ct "Apr."
  | 5 => ct "May"
  | 6 => ct "Jun."
  | 7 => ct "Jul."
  | 8 => ct "Aug."
  | 9 => ct "Sep."
  | 10 => ct "Oct."
  | 11 => ct "Nov."
  | 12 => ct "Dec."
  | _ => CleanText.empty

private def formatPartialYearRangeIEEE (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  match d.endYear with
  | none => startTxt
  | some ey =>
    if ey == d.year then startTxt
    else concatCleanLinear [startTxt, enDashClean, CleanText.ofNat ey]

def formatPartialDateIEEE (d : PartialDate) : CleanText :=
  let yr := formatPartialYearRangeIEEE d
  let base := match d.month with
    | none => yr
    | some m =>
      let mn := monthAbbrevIEEE m
      if mn.isEmpty then yr
      else
        let endMnOpt := d.endMonth.bind fun em =>
          if em != m then
            let emn := monthAbbrevIEEE em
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
          | some emn => concatCleanLinear [mn, ct "/", emn, ct " ", yr]
          | none => concatCleanLinear [mn, ct " ", yr]
  if d.circa then CleanText.append (ct "ca. ") base else base

def formatAccessedDateIEEE (d : PartialDate) : CleanText :=
  formatPartialDateIEEE d

def formatDateStatusIEEE (ds : DateStatus) (pubStatus : Option IEEEPubStatus) :
    CleanText × Bool :=
  match pubStatus with
  | some .earlyAccess =>
    match ds with
    | .published d | .advanceOnline d =>
      (concatCleanLinear [ct "early access, ", formatPartialDateIEEE d], false)
    | _ => (ct "early access", false)
  | some .toBePublished => (ct "to be published", false)
  | some .submittedForPublication => (ct "submitted for publication", false)
  | some .unpublished => (ct "unpublished", false)
  | none =>
    match ds with
    | .published d => (formatPartialDateIEEE d, false)
    | .advanceOnline d =>
      (concatCleanLinear [ct "early access, ", formatPartialDateIEEE d], false)
    | .inPress | .forthcoming => (ct "to be published", false)
    | .noDate => (ct "(n.d.)", true)

def formatDateInParensIEEE (ds : DateStatus) (pubStatus : Option IEEEPubStatus) : CleanText :=
  let (dateTxt, isNoDate) := formatDateStatusIEEE ds pubStatus
  if isNoDate then dateTxt
  else concatCleanLinear [ct "(", dateTxt, ct ")"]

def formatPartialDateYearFirstIEEE (d : PartialDate) : CleanText :=
  let yr := formatPartialYearRangeIEEE d
  let base := match d.month with
    | none => yr
    | some m =>
      let mn := monthAbbrevIEEE m
      if mn.isEmpty then yr
      else match d.day with
        | some day =>
          if 1 <= day && day <= 31 then
            concatCleanLinear [yr, ct ", ", mn, ct " ", CleanText.ofNat day]
          else concatCleanLinear [yr, ct ", ", mn]
        | none => concatCleanLinear [yr, ct ", ", mn]
  if d.circa then CleanText.append (ct "ca. ") base else base

def formatDateYearFirstInParensIEEE (ds : DateStatus) (pubStatus : Option IEEEPubStatus) :
    CleanText :=
  match pubStatus, ds with
  | none, .published d =>
    concatCleanLinear [ct "(", formatPartialDateYearFirstIEEE d, ct ")"]
  | _, _ => formatDateInParensIEEE ds pubStatus

private def hasFourDigitYearChars : List Char → Bool
  | a :: b :: c :: d :: rest =>
    if (a == '1' || a == '2') && isAsciiDigit b && isAsciiDigit c && isAsciiDigit d then true
    else hasFourDigitYearChars (b :: c :: d :: rest)
  | _ => false

def containsFourDigitYear (t : CleanText) : Bool :=
  hasFourDigitYearChars t.chars

end CampCite.IEEE.FormatDates
