import CampCite.Core
import CampCite.APA7.Section

namespace CampCite.APA7

open CampCite.Core

namespace FormatDates

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

def formatPartialYear (d : PartialDate) : CleanText :=
  let base := d.yearText
  if d.circa then CleanText.append (ct "ca. ") base else base

def dateBaseText : DateStatus → CleanText
  | .published d => formatPartialYear d
  | .advanceOnline d => formatPartialYear d
  | .inPress => ct "in press"
  | .forthcoming => ct "forthcoming"
  | .noDate => ct "n.d."

def dateCollisionKey (ds : DateStatus) : List Char :=
  (dateBaseText ds).chars

def needsHyphenSuffix : DateStatus → Bool
  | .noDate | .inPress | .forthcoming => true
  | .published d | .advanceOnline d => d.endYear.isSome

/-- APA 7th §9.47: hyphen before suffix for `n.d.-a`, `in press-a`, and ranges; bare `2020a` for single years. -/
def dateWithSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let base := dateBaseText ds
  match suffix with
  | none => base
  | some ch =>
    if needsHyphenSuffix ds then
      if h : isCleanChars ['-', ch] = true then
        CleanText.append base ⟨['-', ch], h⟩
      else base
    else
      if h : isCleanChars [ch] = true then
        CleanText.append base ⟨[ch], h⟩
      else base

def formatMonthDayYear (d : PartialDate) : CleanText :=
  let yr := CleanText.ofNat d.year
  match d.month, d.day with
  | some m, some day =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [mn, ct " ", CleanText.ofNat day, ct ", ", yr]
  | some m, none =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then yr
    else CleanText.concat [mn, ct " ", yr]
  | none, _ => yr

private def formatMonthDaySpan (d : PartialDate) : Option CleanText :=
  match d.month with
  | some m =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then none
    else
      match d.day with
      | some day =>
        match d.endMonth, d.endDay with
        | some em, some ed =>
          if em != m then
            let emn := PartialDate.monthNameClean em
            if emn.isEmpty then
              some (CleanText.concat [mn, ct " ", CleanText.ofNat day])
            else
              some (CleanText.concat
                [mn, ct " ", CleanText.ofNat day, enDashClean, emn, ct " ", CleanText.ofNat ed])
          else
            some (CleanText.concat
              [mn, ct " ", CleanText.ofNat day, enDashClean, CleanText.ofNat ed])
        | none, some ed =>
          some (CleanText.concat
            [mn, ct " ", CleanText.ofNat day, enDashClean, CleanText.ofNat ed])
        | _, none =>
          some (CleanText.concat [mn, ct " ", CleanText.ofNat day])
      | none =>
        match d.endMonth with
        | some em =>
          if em != m then
            let emn := PartialDate.monthNameClean em
            if emn.isEmpty then some mn
            else some (CleanText.concat [mn, enDashClean, emn])
          else some mn
        | none => some mn
  | none =>
    match Core.FormatNormalize.optTrimNonBlank d.season with
    | some s => some s
    | none => none

/-- APA 7th §9.13: `(2020)`, `(2020, May 14)`, `(2024, July 14–18)`, `(2024, June 30–July 2)`, `(2020, Spring)`. -/
def fullDateRef (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let yr := dateWithSuffix ds suffix
  match ds with
  | .published d | .advanceOnline d =>
    match formatMonthDaySpan d with
    | some span => CleanText.concat [yr, ct ", ", span]
    | none => yr
  | .inPress | .forthcoming | .noDate => yr

/-- APA 7th §8.25: in-text date with optional original publication year (`1920/2020`). -/
def inTextDate (ds : DateStatus) (origDate : Option PartialDate) (suffix : Option Char) : CleanText :=
  let cur := dateWithSuffix ds suffix
  match origDate with
  | none => cur
  | some od => CleanText.concat [formatPartialYear od, ct "/", cur]

end FormatDates

end CampCite.APA7
