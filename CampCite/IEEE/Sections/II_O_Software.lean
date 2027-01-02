import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_O_Software

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def wrapParensIfNeeded (t : CleanText) : CleanText :=
  let t' := stripStrayTrailingPeriod t
  if t'.isEmpty then CleanText.empty
  else if t'.chars.head? == some '(' && t'.chars.getLast? == some ')' then t'
  else concatCleanLinear [ct "(", t', ct ")"]

private def appendSoftwareTail (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let base := ensureTerminalPeriod segs
  match r.url, r.medium.bind SecIII_Online.bracketMedium? with
  | some _, some med => SecIII_Online.appendOnlineTailWithMedium base r med true
  | some _, none => SecIII_Online.appendOnlineTail base r
  | none, some med => SecIII_Online.appendOnlineTail (appendPeriodSegs base [.plain med]) r
  | none, none => SecIII_Online.appendOnlineTail base r

def formatSoftware (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendPeriodSegs s0 [.italic titleTxt]
  let s2 := appendPeriodSegs s1 [.plain (formatDateInParensIEEE r.date r.pubStatus)]
  let repoOpt := r.repository.map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s3 := match repoOpt with
    | some repo => appendPeriodSegs s2 [.plain repo]
    | none => s2
  let verOpt := r.version.map wrapParensIfNeeded
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s4 := match verOpt with
    | some ver => appendPeriodSegs s3 [.plain ver]
    | none => s3
  let pubOpt :=
    (r.publisher <|> r.institution).map stripStrayTrailingPeriod
      |>.bind (fun t => if t.isEmpty then none else some t)
  let s5 := match pubOpt with
    | some pub => appendPeriodSegs s4 [.plain pub]
    | none => s4
  appendSoftwareTail s5 r

def diagnoseSoftware (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Software record requires a non-empty title." r.id]
  else []

end CampCite.IEEE.Sections.II_O_Software
