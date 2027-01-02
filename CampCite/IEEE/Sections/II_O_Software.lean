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

private def formatParenDate (ds : DateStatus) (ps : Option IEEEPubStatus) : CleanText :=
  let (dateTxt, isNoDate) := formatDateStatusIEEE ds ps
  if isNoDate then dateTxt
  else wrapParensIfNeeded dateTxt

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

private def isOnlineMediumLabel (bracketed : CleanText) : Bool :=
  (bracketed.chars.map Title.asciiToLower) == "[online]".toList

private def appendSoftwareTail (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let medOpt := r.medium.map normalizeMediumBracket
    |>.bind (fun t => if t.isEmpty then none else some t)
  match medOpt with
  | none => SecIII_Online.appendOnlineTail (ensureTerminalPeriod segs) r
  | some med =>
    if isOnlineMediumLabel med && r.url.isSome then
      SecIII_Online.appendOnlineTail (ensureTerminalPeriod segs) r
    else
      let accOpt := r.accessedDate.bind fun d =>
        if d.isValid then some (formatAccessedDateIEEE d) else none
      let doiOpt := r.doi.map (SecIII_Online.displayDoiIEEE r.useDoiUrl)
      let urlOpt := r.url.map (fun u => u.raw)
      let s1 := match accOpt with
        | some acc => appendPeriodSegs segs [.plain (concatCleanLinear [ct "Accessed: ", acc])]
        | none => segs
      let s2 := appendPeriodSegs s1 [.plain med]
      let s3 := match doiOpt with
        | some d => appendPeriodSegs s2 [.plain (concatCleanLinear [ct "doi: ", d])]
        | none => s2
      match urlOpt with
      | some u => appendPeriodSegs s3 [.plain (CleanText.append (ct "Available: ") u)]
      | none => ensureTerminalPeriod s3

def formatSoftware (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let s0 : List IEEESegment := if authTxt.isEmpty then [] else [.plain authTxt]
  let s1 := if titleTxt.isEmpty then s0 else appendPeriodSegs s0 [.italic titleTxt]
  let s2 := appendPeriodSegs s1 [.plain (formatParenDate r.date r.pubStatus)]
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
