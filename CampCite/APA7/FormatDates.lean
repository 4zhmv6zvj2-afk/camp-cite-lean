import CampCite.Core
import CampCite.APA7.Section

namespace CampCite.APA7

open CampCite.Core

namespace FormatDates

def formatPartialYear (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  let base := match d.endYear with
    | none => startTxt
    | some ey =>
      if ey == d.year then startTxt
      else CleanText.append startTxt (CleanText.append enDashClean (CleanText.ofNat ey))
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
  | .published d | .advanceOnline d =>
    match d.endYear with
    | some ey => ey != d.year
    | none => false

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
def dateWithSuffix (ds : DateStatus) (suffix : Option Char) : CleanText :=
  attachSuffix (dateBaseText ds) (needsHyphenSuffix ds) suffix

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

private theorem isCleanChars_rev (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars cs.reverse = true := by
  simpa [isCleanChars, List.all_reverse] using h

private def splitSeasonParts (t : CleanText) : List CleanText :=
  let rec go (cur : List Char) (hCur : isCleanChars cur = true) (acc : List CleanText) :
      (cs : List Char) → isCleanChars cs = true → List CleanText
    | [], _ =>
      let finalAcc := if cur.isEmpty then acc else ⟨cur.reverse, isCleanChars_rev cur hCur⟩ :: acc
      finalAcc.reverse
    | c :: rest, hAll =>
      have hSplit : (!isForbiddenControl c) = true ∧ isCleanChars rest = true := by
        simpa only [isCleanChars, List.all_cons, Bool.and_eq_true] using hAll
      if c == '-' || c == '–' then
        let acc' := if cur.isEmpty then acc else ⟨cur.reverse, isCleanChars_rev cur hCur⟩ :: acc
        go [] rfl acc' rest hSplit.2
      else
        go (c :: cur) (by simp only [isCleanChars, List.all_cons, hSplit.1, Bool.true_and]; exact hCur)
          acc rest hSplit.2
  go [] rfl [] t.chars t.clean

private def capitalizeSeasonPart (part : CleanText) : Option CleanText :=
  match Core.FormatNormalize.optTrimNonBlank (some part) with
  | none => none
  | some p =>
    let rec splitWords (cur : List Char) (hCur : isCleanChars cur = true) (acc : List CleanText) :
        (cs : List Char) → isCleanChars cs = true → List CleanText
      | [], _ =>
        let finalAcc := if cur.isEmpty then acc
          else Title.capitalizeClean ⟨cur.reverse, isCleanChars_rev cur hCur⟩ :: acc
        finalAcc.reverse
      | c :: rest, hAll =>
        have hSplit : (!isForbiddenControl c) = true ∧ isCleanChars rest = true := by
          simpa only [isCleanChars, List.all_cons, Bool.and_eq_true] using hAll
        if c == ' ' then
          let acc' := if cur.isEmpty then acc
            else Title.capitalizeClean ⟨cur.reverse, isCleanChars_rev cur hCur⟩ :: acc
          splitWords [] rfl acc' rest hSplit.2
        else
          splitWords (c :: cur)
            (by simp only [isCleanChars, List.all_cons, hSplit.1, Bool.true_and]; exact hCur)
            acc rest hSplit.2
    let words := splitWords [] rfl [] p.chars p.clean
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
def fullDateRef (ds : DateStatus) (suffix : Option Char) : CleanText :=
  let yr := dateWithSuffix ds suffix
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
      match formatMonthDaySpan d with
      | some span => CleanText.concat [yr, ct ", ", span]
      | none => yr
  | .inPress | .forthcoming | .noDate => yr

def formatRefDate (sec : APASection) (ds : DateStatus) (suffix : Option Char) : CleanText :=
  if sec.usesFullDate then fullDateRef ds suffix else dateWithSuffix ds suffix

/-- APA 7th §8.25: in-text date with optional original publication year (`1920/2020`). -/
def inTextDate (ds : DateStatus) (origDate : Option PartialDate) (suffix : Option Char) : CleanText :=
  let cur := dateWithSuffix ds suffix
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
