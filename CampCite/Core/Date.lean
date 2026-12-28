import CampCite.Core.CleanText

namespace CampCite.Core

structure PartialDate where
  year : Nat
  month : Option Nat := none
  day : Option Nat := none
  endYear : Option Nat := none
  season : Option CleanText := none
  deriving DecidableEq, Repr

namespace PartialDate

def isValid (d : PartialDate) : Bool :=
  let yearOk := d.year > 0 && d.year <= 9999
  let monthOk := match d.month with
    | none => true
    | some m => 1 <= m && m <= 12
  let dayOk := match d.day, d.month with
    | none, _ => true
    | some _, none => false
    | some day, some _ => 1 <= day && day <= 31
  let endOk := match d.endYear with
    | none => true
    | some ey => d.year <= ey && ey <= 9999
  yearOk && monthOk && dayOk && endOk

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

def withSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let base := ds.displayText
  match suffix with
  | none => base
  | some ch =>
    if h : isCleanChars [ch] = true then
      CleanText.append base ⟨[ch], h⟩
    else
      base

/-- Section F date ordering: dated works precede undated works; older years precede newer. -/
def sortKey : DateStatus → Nat × Nat
  | .published d => (0, d.year)
  | .advanceOnline d => (0, d.year)
  | .inPress => (1, 0)
  | .forthcoming => (1, 1)
  | .noDate => (2, 0)

def collisionKey : DateStatus → List Char
  | .published d => ['p', ':'] ++ d.yearText.chars
  | .advanceOnline d => ['a', ':'] ++ d.yearText.chars
  | .inPress => ['i']
  | .forthcoming => ['f']
  | .noDate => ['n']

def requiresAccessedDate : DateStatus → Bool
  | .inPress => true
  | .advanceOnline _ => true
  | _ => false

end DateStatus

end CampCite.Core
