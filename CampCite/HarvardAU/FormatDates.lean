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
  match r.date with
  | .noDate =>
    match r.conferenceDate with
    | some cd => .published cd
    | none => .noDate
  | other => other

def formatDateWithSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  attachYearSuffix ds suffix

/-- UNSW accessed date format: `Day Month Year` (`15 April 2016`), `Month Year`, or `Year`. -/
def formatAccessedDateAU (d : PartialDate) : CleanText :=
  PartialDate.formatAccessed d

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
  | .statute pin => pin
  | .timestamp ts => normalizeToAsciiHyphens ts
  | .actSceneLine act scene line => CleanText.concat [act, ct ".", scene, ct ": ", line]
  | .custom text => text

def formatOptLocatorUNSW (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l => if l.isValid then some (formatLocatorUNSW l) else none

end CampCite.HarvardAU.FormatDates
