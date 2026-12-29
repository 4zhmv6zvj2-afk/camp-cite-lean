import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText

namespace CampCite.HarvardAU.FormatDates

open CampCite.Core
open CampCite.HarvardAU.FormatText

/-- UNSW Harvard year display using ASCII hyphen for ranges (`1999-2001`). -/
def formatPartialYearUNSW (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  let base := match d.endYear with
    | none => startTxt
    | some ey =>
      if ey == d.year then startTxt
      else CleanText.concat [startTxt, ct "-", CleanText.ofNat ey]
  if d.circa then CleanText.append (ct "ca. ") base else base

def dateBaseText : DateStatus → CleanText
  | .published d | .advanceOnline d => formatPartialYearUNSW d
  | .inPress => ct "in press"
  | .forthcoming => ct "forthcoming"
  | .noDate => ct "n.d."

def isPhraseStatus : DateStatus → Bool
  | .inPress | .forthcoming => true
  | .published _ | .advanceOnline _ | .noDate => false

/-- UNSW Harvard suffix attachment: `2020a`, `1999-2001a`, `n.d.a`, `in press a`. -/
def attachYearSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let base := dateBaseText ds
  match suffix with
  | none => base
  | some ch =>
    if isPhraseStatus ds then
      if h : isCleanChars [' ', ch] = true then CleanText.append base ⟨[' ', ch], h⟩
      else base
    else
      if h : isCleanChars [ch] = true then CleanText.append base ⟨[ch], h⟩
      else base

def effectiveBibDate (r : HarvardAURecord) : DateStatus :=
  if r.harvardSection.isConference then
    match r.conferenceDate with
    | some cd =>
      match r.date with
      | .noDate => .published cd
      | .published d | .advanceOnline d =>
        if r.harvardSection == .unsw_conference_unpublished &&
           d.month.isNone && cd.month.isSome then
          .published cd
        else r.date
      | other => other
    | none => r.date
  else r.date

def formatDateWithSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  attachYearSuffix ds suffix

/-- UNSW accessed date format: `Day Month Year` (`15 April 2016`), `Month Year`, or `Year`. -/
def formatAccessedDateAU (d : PartialDate) : CleanText :=
  PartialDate.formatAccessed d

/-- US retrieval date format for UNSW Feb 2025 AI template: `February 27, 2025`, `February 2025`, or `2025`. -/
def formatAccessedDateUS (d : PartialDate) : CleanText :=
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

/-- UNSW day-month span: `7 March`, `12-14 May`, `30 April-2 May`, or `May`. -/
def formatDayMonthAU (d : PartialDate) : Option CleanText :=
  match d.month with
  | none => none
  | some m =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then none
    else
      let endMnOpt := d.endMonth.bind fun em =>
        if em != m then
          let emn := PartialDate.monthNameClean em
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
                some (CleanText.concat
                  [CleanText.ofNat day, ct " ", mn, ct "-", CleanText.ofNat ed, ct " ", emn])
              else some (CleanText.concat [CleanText.ofNat day, ct " ", mn, ct "-", emn])
            | none => some (CleanText.concat [CleanText.ofNat day, ct " ", mn, ct "-", emn])
          | none =>
            match d.endDay with
            | some ed =>
              if 1 <= ed && ed <= 31 && ed != day then
                some (CleanText.concat
                  [CleanText.ofNat day, ct "-", CleanText.ofNat ed, ct " ", mn])
              else some (CleanText.concat [CleanText.ofNat day, ct " ", mn])
            | none => some (CleanText.concat [CleanText.ofNat day, ct " ", mn])
        else some mn
      | none =>
        match endMnOpt with
        | some emn => some (CleanText.concat [mn, ct "-", emn])
        | none => some mn

def formatDayMonthFromDateStatus : DateStatus → Option CleanText
  | .published d | .advanceOnline d => if d.isValid then formatDayMonthAU d else none
  | _ => none

/-- Format a `Locator` per UNSW Harvard using ASCII hyphens (`pp. 23-38`, `paras. 2-4`). -/
def formatLocatorUNSW : Locator → CleanText
  | .single p => CleanText.append (ct "p. ") (CleanText.ofNat p)
  | .numericRange s f =>
    CleanText.concat [ct "pp. ", CleanText.ofNat s, ct "-", CleanText.ofNat f]
  | .alphaRange s f =>
    CleanText.concat [ct "pp. ", s, ct "-", f]
  | .roman v =>
    let vn := normalizeToAsciiHyphens v
    if vn.chars.contains '-' then CleanText.append (ct "pp. ") vn
    else CleanText.append (ct "p. ") vn
  | .list ps =>
    let psNorm := ps.map normalizeToAsciiHyphens
    let joined := CleanText.intercalate (ct ", ") psNorm
    let isPlural := psNorm.length > 1 || psNorm.any (fun p => p.chars.contains '-')
    if isPlural then CleanText.append (ct "pp. ") joined
    else CleanText.append (ct "p. ") joined
  | .articleNumber num => CleanText.append (ct "art. ") num
  | .para s none => CleanText.append (ct "para. ") (CleanText.ofNat s)
  | .para s (some f) =>
    CleanText.concat [ct "paras. ", CleanText.ofNat s, ct "-", CleanText.ofNat f]
  | .statute pin =>
    match pin.chars with
    | c :: _ =>
      if isAsciiDigit c then
        if pin.chars.any (fun ch => ch == '-' || ch == '–') then
          CleanText.append (ct "ss. ") pin
        else CleanText.append (ct "s. ") pin
      else pin
    | [] => pin
  | .timestamp ts => normalizeToAsciiHyphens ts
  | .actSceneLine act scene line => CleanText.concat [act, ct ".", scene, ct ": ", line]
  | .custom text => text

def formatOptLocatorUNSW (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l => if l.isValid then some (formatLocatorUNSW l) else none

end CampCite.HarvardAU.FormatDates
