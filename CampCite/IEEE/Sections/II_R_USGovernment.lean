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

private def appendGovAvailability (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let base := ensureTerminalPeriod segs
  let medOpt := r.medium.bind SecIII_Online.bracketMedium?
  let repoOpt := r.repository.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let targetOpt := (r.url.map (fun u => u.raw)) <|> repoOpt
  match targetOpt, medOpt with
  | some _, _ =>
    SecIII_Online.appendAvailabilityTail base r targetOpt (medOpt.getD (ct "Online")) true
  | none, some med =>
    SecIII_Online.appendOnlineTail (appendPeriodSegs base [.plain med]) r
  | none, none =>
    SecIII_Online.appendOnlineTail base r

def formatUSGovernment (r : IEEERecord) : List IEEESegment :=
  let s0 : List IEEESegment := match resolveLegislativeBody r with
    | some body => [.plain body]
    | none => []
  let s1 := match resolveCongressSession r with
    | some cs => appendPeriodSegs s0 [.plain cs]
    | none => s0
  let s2 := appendPeriodSegs s1 [.plain (formatDateYearFirstInParensIEEE r.date r.pubStatus)]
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
