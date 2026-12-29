import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatText

namespace CampCite.APA7

open CampCite.Core

namespace FormatDates

def formatPartialYear (d : PartialDate) (isOngoing : Bool := false) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  let base := match d.endYear with
    | none =>
      if isOngoing then CleanText.concat [startTxt, enDashClean, ct "present"]
      else startTxt
    | some ey =>
      if ey == d.year then startTxt
      else CleanText.append startTxt (CleanText.append enDashClean (CleanText.ofNat ey))
  if d.circa then CleanText.append (ct "ca. ") base else base

def dateBaseText (ds : DateStatus) (isOngoing : Bool := false) : CleanText :=
  match ds with
  | .published d | .advanceOnline d => formatPartialYear d isOngoing
  | .inPress => ct "in press"
  | .forthcoming => ct "forthcoming"
  | .noDate => ct "n.d."

def needsHyphenSuffix (ds : DateStatus) (isOngoing : Bool := false) : Bool :=
  match ds with
  | .noDate | .inPress | .forthcoming => true
  | .published d | .advanceOnline d =>
    match d.endYear with
    | some ey => ey != d.year
    | none => isOngoing

def attachSuffix (base : CleanText) (useHyphen : Bool) (suffix : Option Char) : CleanText :=
  match suffix with
  | none => base
  | some ch =>
    if useHyphen then
      if h : isCleanChars ['-', ch] = true then
        CleanText.append base ⟨['-', ch], h⟩
      else base
    else
      if h : isCleanChars [ch] = true then
        CleanText.append base ⟨[ch], h⟩
      else base

/-- APA 7th §9.47: hyphen before suffix for `n.d.-a`, `in press-a`, and ranges; bare `2020a` for single years. -/
def dateWithSuffix (ds : DateStatus) (suffix : Option Char) (isOngoing : Bool := false) : CleanText :=
  attachSuffix (dateBaseText ds isOngoing) (needsHyphenSuffix ds isOngoing) suffix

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

private def fmtMonthDay (m : Nat) (dayOpt : Option Nat) : Option CleanText :=
  let mn := PartialDate.monthNameClean m
  if mn.isEmpty then none
  else
    match dayOpt with
    | some day => some (CleanText.concat [mn, ct " ", CleanText.ofNat day])
    | none => some mn

private def splitSeasonParts (t : CleanText) : List CleanText :=
  (FormatCommon.splitOnCharClean '-' true t).flatMap (FormatCommon.splitOnCharClean '–' true)

private def capitalizeSeasonPart (part : CleanText) : Option CleanText :=
  match Core.FormatNormalize.optTrimNonBlank (some part) with
  | none => none
  | some p =>
    let words := (FormatCommon.splitWordsClean p).map Title.capitalizeClean
    if words.isEmpty then none else some (CleanText.intercalate (ct " ") words)

private def normalizeSeasonClean (s : CleanText) : Option CleanText :=
  let parts := (splitSeasonParts s).filterMap capitalizeSeasonPart
  if parts.isEmpty then none else some (CleanText.intercalate enDashClean parts)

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
    (Core.FormatNormalize.optTrimNonBlank d.season).bind normalizeSeasonClean

/-- APA 7th §9.13: `(2020)`, `(2020, May 14)`, `(2024, July 14–18)`, `(2024, June 30–July 2)`, `(2020, Spring)`. -/
def fullDateRef (ds : DateStatus) (suffix : Option Char) (isOngoing : Bool := false) : CleanText :=
  let yr := dateWithSuffix ds suffix isOngoing
  match ds with
  | .published d | .advanceOnline d =>
    match d.endYear with
    | some ey =>
      if ey != d.year then
        match d.month with
        | some m =>
          match fmtMonthDay m d.day with
          | some startMd =>
            let pre := if d.circa then ct "ca. " else CleanText.empty
            let startFull := CleanText.concat [pre, CleanText.ofNat d.year, ct ", ", startMd]
            let endYr := attachSuffix (CleanText.ofNat ey) true suffix
            match d.endMonth.bind (fun em => fmtMonthDay em d.endDay) with
            | some endMd => CleanText.concat [startFull, enDashClean, endYr, ct ", ", endMd]
            | none => CleanText.concat [startFull, enDashClean, endYr]
          | none => yr
        | none => yr
      else
        match formatMonthDaySpan d with
        | some span => CleanText.concat [yr, ct ", ", span]
        | none => yr
    | none =>
      if isOngoing then yr
      else
        match formatMonthDaySpan d with
        | some span => CleanText.concat [yr, ct ", ", span]
        | none => yr
  | .inPress | .forthcoming | .noDate => yr

private def seasonOnlyRef (ds : DateStatus) (suffix : Option Char) (isOngoing : Bool := false) : CleanText :=
  let yr := dateWithSuffix ds suffix isOngoing
  match ds with
  | .published d | .advanceOnline d =>
    let singleYear := match d.endYear with | none => true | some ey => ey == d.year
    if singleYear && !isOngoing && d.month.isNone then
      match (Core.FormatNormalize.optTrimNonBlank d.season).bind normalizeSeasonClean with
      | some s => CleanText.concat [yr, ct ", ", s]
      | none => yr
    else yr
  | .inPress | .forthcoming | .noDate => yr

def formatRefDate (sec : APASection) (ds : DateStatus) (suffix : Option Char)
    (isOngoing : Bool := false) : CleanText :=
  if sec.usesFullDate then fullDateRef ds suffix isOngoing
  else if sec == .ch10_1_journal then seasonOnlyRef ds suffix isOngoing
  else dateWithSuffix ds suffix isOngoing

/-- APA 7th §8.25: in-text date with optional original publication year (`1920/2020`). -/
def inTextDate (ds : DateStatus) (origDate : Option PartialDate) (suffix : Option Char)
    (isOngoing : Bool := false) : CleanText :=
  let cur := dateWithSuffix ds suffix isOngoing
  match origDate with
  | none => cur
  | some od => CleanText.concat [formatPartialYear od, ct "/", cur]

def personalCommDateText (genre : Option CleanText) (ds : DateStatus) : CleanText :=
  let label := (Core.FormatNormalize.optTrimNonBlank genre).getD (ct "personal communication")
  let dateTxt := match ds with
    | .published d | .advanceOnline d => formatMonthDayYear d
    | other => dateBaseText other
  CleanText.concat [label, ct ", ", dateTxt]

end FormatDates

end CampCite.APA7
