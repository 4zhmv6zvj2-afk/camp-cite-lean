import CampCite.Core.CleanText

namespace CampCite.Core

structure PartialDate where
  year : Nat
  month : Option Nat := none
  day : Option Nat := none
  endYear : Option Nat := none
  endMonth : Option Nat := none
  endDay : Option Nat := none
  season : Option CleanText := none
  circa : Bool := false
  deriving DecidableEq, Repr

namespace PartialDate

private def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

private def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

def isValid (d : PartialDate) : Bool :=
  let yearOk := d.year > 0 && d.year <= 9999
  let monthOk := match d.month with
    | none => true
    | some m => 1 <= m && m <= 12
  let dayOk := match d.day, d.month with
    | none, _ => true
    | some _, none => false
    | some day, some m => 1 <= day && day <= daysInMonth d.year m
  let endYearOk := match d.endYear with
    | none => true
    | some ey => d.year <= ey && ey <= 9999
  let effEndYear := d.endYear.getD d.year
  let endMonthOk := match d.endMonth, d.month with
    | none, _ => true
    | some _, none => false
    | some em, some m =>
      1 <= em && em <= 12 && (effEndYear != d.year || m <= em)
  let effEndMonth := match d.endMonth with
    | some em => some em
    | none => d.month
  let endDayOk := match d.endDay, d.day, effEndMonth with
    | none, _, _ => true
    | some _, none, _ => false
    | some _, some _, none => false
    | some ed, some sd, some em =>
      1 <= ed && ed <= daysInMonth effEndYear em &&
      (effEndYear != d.year || em != d.month.getD 0 || sd <= ed)
  yearOk && monthOk && dayOk && endYearOk && endMonthOk && endDayOk

def yearText (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  match d.endYear with
  | none => startTxt
  | some ey =>
    CleanText.append startTxt (CleanText.append (CleanText.mkClean "–") (CleanText.ofNat ey))

def monthNameClean (m : Nat) : CleanText :=
  match m with
  | 1 => CleanText.mkClean "January"
  | 2 => CleanText.mkClean "February"
  | 3 => CleanText.mkClean "March"
  | 4 => CleanText.mkClean "April"
  | 5 => CleanText.mkClean "May"
  | 6 => CleanText.mkClean "June"
  | 7 => CleanText.mkClean "July"
  | 8 => CleanText.mkClean "August"
  | 9 => CleanText.mkClean "September"
  | 10 => CleanText.mkClean "October"
  | 11 => CleanText.mkClean "November"
  | 12 => CleanText.mkClean "December"
  | _ => CleanText.empty

/-- CTR 13th accessed date format: `D Month YYYY` (day without leading zero). -/
def formatAccessed (d : PartialDate) : CleanText :=
  let sp := CleanText.mkClean " "
  let yr := CleanText.ofNat d.year
  match d.day, d.month with
  | some day, some m =>
    let mn := monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [CleanText.ofNat day, sp, mn, sp, yr]
  | none, some m =>
    let mn := monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [mn, sp, yr]
  | _, _ => yr

def formatMonthDayYear (d : PartialDate) : CleanText :=
  let sp := CleanText.mkClean " "
  let yr := CleanText.ofNat d.year
  match d.month, d.day with
  | some m, some day =>
    let mn := monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [mn, sp, CleanText.ofNat day, CleanText.mkClean ", ", yr]
  | some m, none =>
    let mn := monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [mn, sp, yr]
  | none, _ => yr

end PartialDate

inductive DateStatus where
  | published (d : PartialDate)
  | inPress
  | forthcoming
  | advanceOnline (d : PartialDate)
  | noDate
  deriving DecidableEq, Repr

namespace DateStatus

def isValid : DateStatus → Bool
  | .published d => d.isValid
  | .advanceOnline d => d.isValid
  | .inPress => true
  | .forthcoming => true
  | .noDate => true

def displayText : DateStatus → CleanText
  | .published d => d.yearText
  | .inPress => CleanText.mkClean "in press"
  | .forthcoming => CleanText.mkClean "forthcoming"
  | .advanceOnline d => d.yearText
  | .noDate => CleanText.mkClean "no date"

def isPhraseStatus : DateStatus → Bool
  | .inPress | .forthcoming | .noDate => true
  | .published _ | .advanceOnline _ => false

def withSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let base := ds.displayText
  match suffix with
  | none => base
  | some ch =>
    if ds.isPhraseStatus then
      if h : isCleanChars [' ', ch] = true then
        CleanText.append base ⟨[' ', ch], h⟩
      else
        base
    else
      if h : isCleanChars [ch] = true then
        CleanText.append base ⟨[ch], h⟩
      else
        base

/-- Section F date ordering: dated works precede undated; older years precede newer; single year precedes range. -/
def sortKey : DateStatus → Nat × Nat × Nat
  | .published d => (0, d.year, d.endYear.getD 0)
  | .advanceOnline d => (0, d.year, d.endYear.getD 0)
  | .inPress => (1, 0, 0)
  | .forthcoming => (1, 1, 0)
  | .noDate => (2, 0, 0)

def collisionKey (ds : DateStatus) : List Char :=
  ds.displayText.chars

def requiresAccessedDate : DateStatus → Bool
  | .inPress => true
  | .advanceOnline _ => true
  | _ => false

end DateStatus

end CampCite.Core
