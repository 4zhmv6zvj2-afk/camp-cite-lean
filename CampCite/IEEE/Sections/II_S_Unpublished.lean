import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_S_Unpublished

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def hasPaperPrefix (t : CleanText) : Bool :=
  let low := (Title.trimCollapseClean t).chars.map Title.asciiToLower
  let prefixes : List (List Char) :=
    ["paper ", "rep.", "rep ", "no."].map String.toList
  prefixes.any (listHasPrefix low)

private def formatPaperNumber (opt : Option CleanText) : Option CleanText :=
  opt.bind fun p =>
    let p' := stripTrailingCommasClean (stripStrayTrailingPeriod p)
    if p'.isEmpty then none
    else if hasPaperPrefix p' then some p'
    else some (CleanText.append (ct "Paper ") p')

private def formatArxivId (t : CleanText) : Option CleanText :=
  let t' := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if t'.isEmpty then none
  else
    let low := t'.chars.map Title.asciiToLower
    if listHasPrefix low "arxiv:".toList then
      let restChars := t'.chars.drop 6
      match CleanText.ofChars? restChars with
      | some rest =>
        if rest.isEmpty then none
        else some (CleanText.append (ct "arXiv:") rest)
      | none => none
    else
      some (CleanText.append (ct "arXiv:") t')

def formatPrivateComm (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then [.plain (ct "private communication")]
    else [.plain (concatCleanLinear [authTxt, ct ", private communication"])]
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s1 :=
    if isNoDate then appendPeriodSegs s0 [.plain dateTxt]
    else addCommaPlain s0 (some dateTxt)
  SecIII_Online.appendOnlineTail s1 r

def formatUnpublished (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let repoOpt := r.repository.map stripTrailingCommasClean
    |>.bind (fun t => if t.isEmpty then none else some t)
  let paperOpt := formatPaperNumber (r.paperNumber <|> r.reportNumber)
  let hasArchiveInfo := repoOpt.isSome || paperOpt.isSome
  let s1 := addCommaPlain s0 repoOpt
  let s2 := addCommaPlain s1 paperOpt
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s3 :=
    if hasArchiveInfo then
      if isNoDate then s2
      else addCommaPlain s2 (some dateTxt)
    else
      match r.pubStatus with
      | some _ => addCommaPlain s2 (some dateTxt)
      | none =>
        let withUnpub := addCommaPlain s2 (some (ct "unpublished"))
        if isNoDate then withUnpub
        else addCommaPlain withUnpub (some dateTxt)
  SecIII_Online.appendOnlineTail s3 r

def formatPreprintArxiv (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  let s1 :=
    if isNoDate then appendPeriodSegs s0 [.plain dateTxt]
    else addCommaPlain s0 (some dateTxt)
  let s2 := match r.arxivId.bind formatArxivId with
    | some aid => appendCommaSegs s1 [.italic aid]
    | none => s1
  SecIII_Online.appendOnlineTail s2 r

def diagnosePrivateComm (r : IEEERecord) : List Diagnostic :=
  if r.creators.isEmpty then
    [missingDiag "MISSING_CREATOR" "Private communication requires at least one communicator." r.id]
  else []

def diagnoseUnpublished (r : IEEERecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Unpublished paper record requires a non-empty title." r.id]
  else []

def diagnosePreprintArxiv (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "arXiv preprint record requires a non-empty title." r.id]
    else []
  let idDiag :=
    if r.arxivId.isNone then
      [missingDiag "MISSING_ARXIV_ID" "arXiv preprint record requires an arXiv identifier." r.id]
    else []
  titleDiag ++ idDiag

end CampCite.IEEE.Sections.II_S_Unpublished
