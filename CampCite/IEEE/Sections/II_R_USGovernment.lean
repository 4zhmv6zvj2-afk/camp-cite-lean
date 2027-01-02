import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_R_USGovernment

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def formatGovPartialDate (d : PartialDate) : CleanText :=
  let startTxt := CleanText.ofNat d.year
  let yr := match d.endYear with
    | none => startTxt
    | some ey =>
      if ey == d.year then startTxt
      else concatCleanLinear [startTxt, enDashClean, CleanText.ofNat ey]
  let yrCirca := if d.circa then CleanText.append (ct "ca. ") yr else yr
  match d.month with
  | none => concatCleanLinear [ct "(", yrCirca, ct ")"]
  | some m =>
    let mn := monthAbbrevIEEE m
    if mn.isEmpty then concatCleanLinear [ct "(", yrCirca, ct ")"]
    else
      match d.day with
      | some day =>
        if 1 <= day && day <= 31 then
          concatCleanLinear [ct "(", yrCirca, ct ", ", mn, ct " ", CleanText.ofNat day, ct ")"]
        else
          concatCleanLinear [ct "(", yrCirca, ct ", ", mn, ct ")"]
      | none =>
        concatCleanLinear [ct "(", yrCirca, ct ", ", mn, ct ")"]

-- IEEE §II.R uses year-first parenthesized date: (YYYY, Mon. D).
private def formatGovParenDate (ds : DateStatus) (ps : Option IEEEPubStatus) : CleanText :=
  match ps with
  | none =>
    match ds with
    | .published d => formatGovPartialDate d
    | .advanceOnline d => formatGovPartialDate d
    | .noDate => ct "(n.d.)"
    | .inPress | .forthcoming => ct "(to be published)"
  | some _ =>
    let (dateTxt, isNoDate) := formatDateStatusIEEE ds ps
    if isNoDate then dateTxt
    else concatCleanLinear [ct "(", dateTxt, ct ")"]

private def resolveLegislativeBody (r : IEEERecord) : Option CleanText :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  if !authTxt.isEmpty then some authTxt
  else
    (r.institution <|> r.jurisdiction <|> r.publisher).map stripStrayTrailingPeriod
      |>.bind (fun t => if t.isEmpty then none else some t)

private def resolveCongressSession (r : IEEERecord) : Option CleanText :=
  let cleanOpt (o : Option CleanText) : Option CleanText :=
    o.map stripStrayTrailingPeriod |>.bind (fun t => if t.isEmpty then none else some t)
  match cleanOpt r.series, cleanOpt r.partLabel with
  | some s, some pl => some (concatCleanLinear [stripTrailingCommasClean s, ct ", ", pl])
  | some s, none => some s
  | none, some pl => some pl
  | none, none =>
    match cleanOpt r.volume, cleanOpt r.issue with
    | some v, some i => some (concatCleanLinear [stripTrailingCommasClean v, ct ", ", i])
    | some v, none => some v
    | none, some i => some i
    | none, none => none

private def normalizeMediumBracket (m : CleanText) : CleanText :=
  let trimmed := stripStrayTrailingPeriod m
  let inner :=
    if trimmed.chars.head? == some '[' && trimmed.chars.getLast? == some ']' then
      trimmed.chars.drop 1 |>.dropLast
    else
      trimmed.chars
  match CleanText.ofChars? inner with
  | some c =>
    let c' := stripStrayTrailingPeriod c
    if c'.isEmpty then CleanText.empty
    else concatCleanLinear [ct "[", c', ct "]"]
  | none => CleanText.empty

private def appendGovAvailability (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let medOpt := r.medium.map normalizeMediumBracket
    |>.bind (fun t => if t.isEmpty then none else some t)
  let repoOpt := r.repository.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let base := ensureTerminalPeriod segs
  match r.url, repoOpt, medOpt with
  | some _, _, none => SecIII_Online.appendOnlineTail base r
  | some u, _, some med =>
    let accOpt := r.accessedDate.bind fun d =>
      if d.isValid then some (formatAccessedDateIEEE d) else none
    let doiOpt := r.doi.map (SecIII_Online.displayDoiIEEE r.useDoiUrl)
    let s1 := match accOpt with
      | some acc => appendPeriodSegs base [.plain (concatCleanLinear [ct "Accessed: ", acc])]
      | none => base
    let s2 := match doiOpt with
      | some d => appendPeriodSegs s1 [.plain (concatCleanLinear [ct "doi: ", d])]
      | none => s1
    appendPeriodSegs s2 [.plain (concatCleanLinear [med, ct ". Available: ", u.raw])]
  | none, some repo, _ =>
    let med := medOpt.getD (ct "[Online]")
    let accOpt := r.accessedDate.bind fun d =>
      if d.isValid then some (formatAccessedDateIEEE d) else none
    let doiOpt := r.doi.map (SecIII_Online.displayDoiIEEE r.useDoiUrl)
    let s1 := match accOpt with
      | some acc => appendPeriodSegs base [.plain (concatCleanLinear [ct "Accessed: ", acc])]
      | none => base
    let s2 := match doiOpt with
      | some d => appendPeriodSegs s1 [.plain (concatCleanLinear [ct "doi: ", d])]
      | none => s1
    appendPeriodSegs s2 [.plain (concatCleanLinear [med, ct ". Available: ", repo])]
  | none, none, some med =>
    SecIII_Online.appendOnlineTail (appendPeriodSegs base [.plain med]) r
  | none, none, none =>
    SecIII_Online.appendOnlineTail base r

def formatUSGovernment (r : IEEERecord) : List IEEESegment :=
  let s0 : List IEEESegment := match resolveLegislativeBody r with
    | some body => [.plain body]
    | none => []
  let s1 := match resolveCongressSession r with
    | some cs => appendPeriodSegs s0 [.plain cs]
    | none => s0
  let s2 := appendPeriodSegs s1 [.plain (formatGovParenDate r.date r.pubStatus)]
  let billOpt := (r.legalCitation <|> r.reportNumber <|> r.paperNumber).map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let billTitleSeg : List IEEESegment :=
    match billOpt with
    | some b =>
      if titleTxt.isEmpty then [.italic b]
      else [.italic (concatCleanLinear [b, ct ", ", titleTxt])]
    | none =>
      if titleTxt.isEmpty then [] else [.italic titleTxt]
  let s3 := appendPeriodSegs s2 billTitleSeg
  appendGovAvailability s3 r

def diagnoseUSGovernment (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty && r.legalCitation.isNone then
    [missingDiag "MISSING_TITLE" "U.S. government document requires a title or bill/resolution citation." r.id]
  else []

end CampCite.IEEE.Sections.II_R_USGovernment
