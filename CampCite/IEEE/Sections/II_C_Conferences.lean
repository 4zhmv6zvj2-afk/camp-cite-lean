import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_C_Conferences

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def resolveConfName (r : IEEERecord) : Option CleanText :=
  match r.conferenceName with
  | some c =>
    let t := stripTrailingCommasClean c
    if t.isEmpty then none else some t
  | none =>
    r.containerTitle.bind fun c =>
      let t := stripTrailingCommasClean c.text
      if t.isEmpty then none else some t

private def resolveConfLocation (r : IEEERecord) : Option CleanText :=
  match r.conferenceLocation with
  | some loc => some loc
  | none => r.publisherPlace

private def formatPaperNumber? (pnOpt : Option CleanText) : Option CleanText :=
  pnOpt.bind fun pn =>
    let t := stripTrailingCommasClean pn
    if t.isEmpty then none
    else
      let low := t.chars.map Title.asciiToLower
      if listHasPrefix low "paper ".toList then some t
      else some (CleanText.append (ct "Paper ") t)

private def formatSeriesIn? (sOpt : Option CleanText) : Option CleanText :=
  sOpt.bind fun s =>
    let t := stripTrailingCommasClean s
    if t.isEmpty then none
    else
      let low := t.chars.map Title.asciiToLower
      if listHasPrefix low "in ".toList then some t
      else some (CleanText.append (ct "in ") t)

private def formatPresentedClause (conf : CleanText) : CleanText :=
  let low := conf.chars.map Title.asciiToLower
  if listHasPrefix low "presented at ".toList then conf
  else if listHasPrefix low "the ".toList then CleanText.append (ct "presented at ") conf
  else CleanText.append (ct "presented at the ") conf

private def formatOnlinePresentedClause (conf : CleanText) : CleanText :=
  let low := conf.chars.map Title.asciiToLower
  if listHasPrefix low "presented at ".toList then conf
  else CleanText.append (ct "Presented at ") conf

private def appendAfterOptionalEditor (afterEd : Bool) (segs : List IEEESegment)
    (piece : CleanText) : List IEEESegment :=
  if afterEd then appendSpaceSegs segs [.plain piece]
  else addCommaPlain segs (some piece)

def formatPresented (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let s1 := match resolveConfName r with
    | some conf => appendCommaSegs s0 [.plain (formatPresentedClause conf)]
    | none => s0
  let s2 := addCommaPlain s1 (resolveConfLocation r)
  let s3 :=
    match r.conferenceDate with
    | some cd =>
      if cd.isValid then addCommaPlain s2 (some (formatPartialDateIEEE cd))
      else s2
    | none =>
      let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
      if isNoDate then appendPeriodSegs s2 [.plain dateTxt]
      else addCommaPlain s2 (some dateTxt)
  let s4 := addCommaPlain s3 (formatPaperNumber? r.paperNumber)
  SecIII_Online.appendOnlineTail s4 r

def formatProceedings (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := quoteWithComma (renderTitleSentenceIEEE r.titlePreserveCase r.title)
  let s0 : List IEEESegment :=
    if authTxt.isEmpty then
      if titleTxt.isEmpty then [] else [.plain titleTxt]
    else if titleTxt.isEmpty then [.plain authTxt]
    else [.plain (concatCleanLinear [authTxt, ct ", ", titleTxt])]
  let confOpt := resolveConfName r
  let s1 := match confOpt with
    | some conf => appendCommaSegs s0 [.plain (ct "in "), .italic conf]
    | none => s0
  let s2 := addCommaPlain s1 (formatSeriesIn? r.series)
  let s3 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s2 (some (CleanText.append (ct "vol. ") v))
    | none => s2
  let s4 := match r.issue.bind cleanIssueNum? with
    | some i => addCommaPlain s3 (some (CleanText.append (ct "no. ") i))
    | none => s3
  let s5 := addCommaPlain s4 (r.edition.bind formatEditionIEEE?)
  let edOpt := formatEditorsWithLabel r.editors
  let s6 := addCommaPlain s5 edOpt
  let (s7, afterEd) :=
    match r.publisher with
    | some _ =>
      let placeOpt := match r.publisherPlace with
        | some p => some p
        | none => r.conferenceLocation
      match formatPlacePublisher placeOpt r.publisher r.originalLanguage with
      | some pp => (appendPeriodSegs s6 [.plain pp], false)
      | none => (s6, edOpt.isSome)
    | none =>
      match resolveConfLocation r with
      | some loc => (appendAfterOptionalEditor edOpt.isSome s6 loc, false)
      | none => (s6, edOpt.isSome)
  let confHasYear := match confOpt with
    | some c => containsFourDigitYear c
    | none => false
  let s8 :=
    match r.conferenceDate with
    | some cd =>
      if cd.isValid then appendAfterOptionalEditor afterEd s7 (formatPartialDateIEEE cd)
      else s7
    | none =>
      let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
      if isNoDate then
        if confHasYear then s7 else appendPeriodSegs s7 [.plain dateTxt]
      else appendAfterOptionalEditor afterEd s7 dateTxt
  let s9 := addCommaPlain s8 (formatPaperNumber? r.paperNumber)
  let artNumOpt := r.articleNumber.bind cleanArticleNum?
  let locOpt := match r.locator with
    | some (.articleNumber _) => if artNumOpt.isSome then none else formatOptIEEELocator r.locator
    | loc => formatOptIEEELocator loc
  let s10 := addCommaPlain s9 locOpt
  let s11 := match artNumOpt with
    | some a => addCommaPlain s10 (some (CleanText.append (ct "Art. no. ") a))
    | none => s10
  SecIII_Online.appendOnlineTail s11 r

private def isSingleOrgCreator : List Contributor → Bool
  | [.organisation _] => true
  | _ => false

def formatOnlinePaper (r : IEEERecord) : List IEEESegment :=
  let authBase := joinContributorsIEEE r.hasEtAl r.creators
  let s0 : List IEEESegment :=
    if !authBase.isEmpty then
      if isSingleOrgCreator r.creators then
        addCommaPlain [.plain authBase] r.publisherPlace
      else [.plain authBase]
    else
      match r.institution with
      | some inst => addCommaPlain [.plain inst] r.publisherPlace
      | none =>
        match r.publisher with
        | some pub => addCommaPlain [.plain pub] r.publisherPlace
        | none => []
  let dateParen :=
    match r.conferenceDate with
    | some cd =>
      if cd.isValid && r.date == .noDate && r.pubStatus.isNone then
        concatCleanLinear [ct "(", formatPartialDateIEEE cd, ct ")"]
      else formatDateInParensIEEE r.date r.pubStatus
    | none => formatDateInParensIEEE r.date r.pubStatus
  let s1 := appendPeriodSegs s0 [.plain dateParen]
  let titleTxt := renderTitleSentenceIEEE r.titlePreserveCase r.title
  let s2 :=
    if titleTxt.isEmpty then s1
    else appendPeriodSegs s1 [.plain titleTxt]
  let s3 :=
    match resolveConfName r with
    | some conf =>
      let pres := appendPeriodSegs s2 [.plain (formatOnlinePresentedClause conf)]
      addCommaPlain pres r.conferenceLocation
    | none => s2
  let med := match r.medium with
    | some m => m
    | none => ct "Online"
  SecIII_Online.appendOnlineTailWithMedium s3 r med true

def diagnosePresented (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Presented conference paper requires a non-empty paper title." r.id]
    else []
  let confDiag :=
    if (resolveConfName r).isNone then
      [missingDiag "MISSING_CONFERENCE_NAME" "Presented conference paper requires a non-empty conference name." r.id]
    else []
  titleDiag ++ confDiag

def diagnoseProceedings (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Conference proceedings paper requires a non-empty paper title." r.id]
    else []
  let confDiag :=
    if (resolveConfName r).isNone then
      [missingDiag "MISSING_CONFERENCE_NAME" "Conference proceedings paper requires a non-empty conference name." r.id]
    else []
  titleDiag ++ confDiag

def diagnoseOnlinePaper (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Online conference paper requires a non-empty paper title." r.id]
    else []
  let confDiag :=
    if (resolveConfName r).isNone then
      [missingDiag "MISSING_CONFERENCE_NAME" "Online conference paper requires a non-empty conference name." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online conference paper is missing a URL." r.id .warning]
    else []
  titleDiag ++ confDiag ++ urlDiag

end CampCite.IEEE.Sections.II_C_Conferences
