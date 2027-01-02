import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates

namespace CampCite.Vancouver.FormatCommon

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates

/-- Vancouver / NLM Citing Medicine uses plain text exclusively (zero italics). -/
def renderPlainText (t : CleanText) : StyledText :=
  if t.isEmpty then [] else [StyledText.plainRun t]

def endsWithTerminalPunct (t : CleanText) : Bool :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '.' :: _ | '?' :: _ | '!' :: _ => true
  | _ => false

def ensurePeriod (t : CleanText) : CleanText :=
  let cleaned := stripTrailingWhere (fun c => c == ',' || c == ';' || c == ':' || isUnicodeWhitespace c) t
  if cleaned.isEmpty then CleanText.empty
  else if endsWithTerminalPunct cleaned then cleaned
  else CleanText.append cleaned (ct ".")

def ensureSemicolon (t : CleanText) : CleanText :=
  let cleaned := stripTrailingWhere (fun c => c == ',' || c == '.' || c == ':' || isUnicodeWhitespace c) t
  if cleaned.isEmpty then CleanText.empty
  else if cleaned.chars.getLast? == some ';' then cleaned
  else CleanText.append cleaned (ct ";")

def appendSpace (a b : CleanText) : CleanText :=
  if b.isEmpty then a
  else if a.isEmpty then b
  else
    match a.chars.getLast? with
    | some c => if isUnicodeWhitespace c then CleanText.append a b else concatCleanLinear [a, ct " ", b]
    | none => b

def appendPeriod (a b : CleanText) : CleanText :=
  if b.isEmpty then a
  else if a.isEmpty then b
  else appendSpace (ensurePeriod a) b

def appendSemicolon (a b : CleanText) : CleanText :=
  if b.isEmpty then a
  else if a.isEmpty then b
  else appendSpace (ensureSemicolon a) b

def appendComma (a b : CleanText) : CleanText :=
  if b.isEmpty then a
  else if a.isEmpty then b
  else concatCleanLinear [stripTrailingCommasClean a, ct ", ", b]

def appendOptPeriod (a : CleanText) (b? : Option CleanText) : CleanText :=
  match b? with
  | none => a
  | some b => appendPeriod a b

def bracketTag? (m : CleanText) : Option CleanText :=
  let t := stripStrayTrailingPeriod m
  let cs0 := match t.chars with
    | '[' :: rest => rest
    | cs => cs
  let cs1 := match cs0.reverse with
    | ']' :: revRest => revRest.reverse
    | _ => cs0
  match CleanText.ofChars? cs1 with
  | some inner =>
    let cleanInner := stripStrayTrailingPeriod inner
    if cleanInner.isEmpty then none
    else some (concatCleanLinear [ct "[", cleanInner, ct "]"])
  | none => none

def formatTitleWithMedium (r : VancouverRecord) (mediumOpt : Option CleanText) : CleanText :=
  let base := renderTitleSentenceVancouver r.titlePreserveCase r.title
  let withTrans := match r.translatedTitle with
    | none => base
    | some tr =>
      let trClean := stripStrayTrailingPeriod tr
      if trClean.isEmpty then base
      else
        let bracketed := concatCleanLinear [ct "[", trClean, ct "]"]
        if base.isEmpty then bracketed
        else appendSpace base bracketed
  match mediumOpt.bind bracketTag? with
  | none => withTrans
  | some tag => appendSpace withTrans tag

def formatPlacePublisherVancouver (place pub : Option CleanText) : Option CleanText :=
  let pOpt := place.map (fun t => stripTrailingWhere isTrailingNoiseChar (stripStrayTrailingPeriod t))
    |>.bind (fun t => if t.isEmpty then none else some t)
  let bOpt := pub.map (fun t => stripTrailingWhere isTrailingNoiseChar (stripStrayTrailingPeriod t))
    |>.bind (fun t => if t.isEmpty then none else some t)
  match pOpt, bOpt with
  | some p, some b => some (concatCleanLinear [p, ct ": ", b])
  | none, some b => some b
  | some p, none => some p
  | none, none => none

def displayDoiVancouver (u : NormalizedUrl) : CleanText :=
  let low := u.raw.chars.map Title.asciiToLower
  let dropN :=
    match stripDoiPrefixChars low with
    | some rest => low.length - rest.length
    | none => if listHasPrefix low "doi:".toList then 4 else 0
  if dropN == 0 then u.raw
  else ⟨u.raw.chars.drop dropN, isCleanChars_drop dropN u.raw.chars u.raw.clean⟩

def formatPmidPmcid? (pmidOpt pmcidOpt : Option CleanText) : Option CleanText :=
  let pmid := pmidOpt.bind (stripPrefixesCI (["pubmed pmid:", "pmid:"].map String.toList))
    |>.map (CleanText.append (ct "PMID: "))
  let pmcid := pmcidOpt.bind (stripPrefixesCI
    (["pubmed central pmcid:", "pmcid:"].map String.toList))
    |>.map (CleanText.append (ct "PMCID: "))
  match pmid, pmcid with
  | some p, some c => some (concatCleanLinear [p, ct "; ", c, ct "."])
  | some p, none => some (CleanText.append p (ct "."))
  | none, some c => some (CleanText.append c (ct "."))
  | none, none => none

/-- Appends language note, `Available from: URL` (no trailing period on URL), `doi:`, and `PMID:`/`PMCID:`. -/
def appendIdentifiersTail (body : CleanText) (r : VancouverRecord) : CleanText :=
  let sLang := match r.originalLanguage with
    | some lang =>
      let l := stripStrayTrailingPeriod lang
      if l.isEmpty then ensurePeriod body
      else ensurePeriod (appendPeriod body l)
    | none => ensurePeriod body
  let (sUrl, endedWithUrl) := match r.url with
    | some u => (appendPeriod sLang (CleanText.append (ct "Available from: ") u.raw), true)
    | none => (sLang, false)
  let (sDoi, endedAfterDoi) := match r.doi with
    | some d =>
      let doiPiece := concatCleanLinear [ct "doi: ", displayDoiVancouver d, ct "."]
      if endedWithUrl then (appendSpace sUrl doiPiece, false)
      else (appendPeriod sUrl doiPiece, false)
    | none => (sUrl, endedWithUrl)
  match formatPmidPmcid? r.pmid r.pmcid with
  | some idPiece =>
    if endedAfterDoi then appendSpace sDoi idPiece
    else appendPeriod sDoi idPiece
  | none => sDoi

def appendCitedBracket (base : CleanText) (r : VancouverRecord)
    (sepFn : CleanText → CleanText → CleanText := appendSpace) : CleanText :=
  match formatCitedBracketVancouver r.updatedDate r.accessedDate with
  | some br => sepFn base br
  | none => base

def formatDateWithCited (r : VancouverRecord) (includeCited : Bool := true) : CleanText :=
  let dateTxt := formatDateStatusVancouver r.date
  if includeCited then appendCitedBracket dateTxt r else dateTxt

/-- NLM Citing Medicine Ch. 1/23 journal date/volume/issue/part/suppl/page collation. -/
def formatJournalCollation (r : VancouverRecord) (includeCited : Bool) : CleanText :=
  let dateWithCited := formatDateWithCited r includeCited
  let volOpt := r.volume.bind cleanVolumeNum?
  let issOpt := r.issue.bind cleanIssueNum?
  let partOpt := r.partLabel.bind cleanPartLabel?
  let supOpt := r.supplement.bind cleanSupplement?
  let parenParts : List CleanText :=
    ([issOpt,
      partOpt.map (CleanText.append (ct "Pt ")),
      if issOpt.isSome then supOpt.map (CleanText.append (ct "Suppl ")) else none]).filterMap id
  let parenTxt :=
    if parenParts.isEmpty then CleanText.empty
    else concatCleanLinear [ct "(", intercalateCleanLinear (ct " ") parenParts, ct ")"]
  let volSupTxt :=
    if issOpt.isNone then
      match supOpt with
      | some sup => CleanText.append (ct " Suppl ") sup
      | none => CleanText.empty
    else CleanText.empty
  let volBlock := match volOpt with
    | some v => concatCleanLinear [v, volSupTxt, parenTxt]
    | none =>
      if !parenTxt.isEmpty then parenTxt
      else match supOpt with
        | some sup => CleanText.append (ct "Suppl ") sup
        | none => CleanText.empty
  let pageOpt : Option CleanText :=
    match r.articleNumber.bind cleanArticleNum? with
    | some art => some art
    | none => formatOptBarePagesVancouver r.locator
  match volBlock.isEmpty, pageOpt with
  | false, some p => concatCleanLinear [dateWithCited, ct ";", volBlock, ct ":", p]
  | false, none => concatCleanLinear [dateWithCited, ct ";", volBlock]
  | true, some p => concatCleanLinear [dateWithCited, ct ":", p]
  | true, none => dateWithCited

def formatPublicationBlock (r : VancouverRecord) (placeFallback pubFallback : Option CleanText)
    (includeCited : Bool) : CleanText :=
  let ppOpt := formatPlacePublisherVancouver (r.publisherPlace <|> placeFallback)
    (r.publisher <|> pubFallback)
  let dateFull := formatDateWithCited r includeCited
  match ppOpt with
  | some pp => appendSemicolon pp dateFull
  | none => dateFull

def appendSeriesAndExtent (body : CleanText) (r : VancouverRecord) : CleanText :=
  let s1 := match r.extent with
    | some ext => appendPeriod body (stripStrayTrailingPeriod ext)
    | none => body
  match r.series with
  | some ser =>
    let sClean := stripStrayTrailingPeriod ser
    if sClean.isEmpty then s1
    else appendPeriod s1 (concatCleanLinear [ct "(", sClean, ct ")"])
  | none => s1

def appendBookTail (s0 : CleanText) (r : VancouverRecord) (includeCited : Bool) : CleanText :=
  let s1 := appendOptPeriod s0 (r.edition.bind formatEditionVancouver?)
  let s2 := appendOptPeriod s1 (formatTranslatorsVancouver false r.translators)
  let s3 := appendPeriod s2 (formatPublicationBlock r none r.institution includeCited)
  let s4 := appendOptPeriod s3 (formatOptBookPagesVancouver r.locator)
  let s5 := appendSeriesAndExtent s4 r
  appendIdentifiersTail s5 r

def formatBookCommon (r : VancouverRecord) (isOnline : Bool) : CleanText :=
  let lead :=
    let auth := joinContributorsVancouver r.hasEtAl r.creators
    if !auth.isEmpty then auth
    else (formatEditorsVancouver r.hasEtAl r.editors).getD CleanText.empty
  let mediumOpt := if isOnline then r.medium <|> some (ct "Internet") else r.medium
  let title := formatTitleWithMedium r mediumOpt
  let s0 := appendPeriod lead title
  let s1 :=
    if !r.creators.isEmpty then appendOptPeriod s0 (formatEditorsVancouver false r.editors)
    else s0
  appendBookTail s1 r isOnline

def formatInContainerHead (r : VancouverRecord) (mediumOpt : Option CleanText) : CleanText :=
  let edPart := formatEditorsVancouver false r.editors
  let contTitle := match r.containerTitle with
    | some c =>
      let base := stripStrayTrailingPeriod c.text
      match mediumOpt.bind bracketTag? with
      | some tag => appendSpace base tag
      | none => base
    | none => CleanText.empty
  match edPart with
  | some ed => appendPeriod (CleanText.append (ct "In: ") ed) contTitle
  | none => if contTitle.isEmpty then CleanText.empty else CleanText.append (ct "In: ") contTitle

def formatBookChapterCommon (r : VancouverRecord) (isOnline : Bool) : CleanText :=
  let auth := joinContributorsVancouver r.hasEtAl r.creators
  let chapTitle := formatTitleWithMedium r none
  let s0 := appendPeriod auth chapTitle
  let mediumOpt := if isOnline then r.medium <|> some (ct "Internet") else r.medium
  let s1 := appendPeriod s0 (formatInContainerHead r mediumOpt)
  appendBookTail s1 r isOnline

def diagnoseKindTitleUrl (kindLabel : CleanText) (allowDoi : Bool)
    (r : VancouverRecord) : List Diagnostic :=
  let titleDiag : List Diagnostic :=
    if r.title.isEmpty then
      [{ code := ct "MISSING_TITLE"
         severity := .error
         recordId := some r.id
         message := CleanText.append kindLabel (ct " record requires a non-empty title.") }]
    else []
  let urlMissing := if allowDoi then r.url.isNone && r.doi.isNone else r.url.isNone
  let urlSuffix :=
    if allowDoi then ct " record is missing a URL or DOI."
    else ct " record is missing a URL."
  let urlDiag : List Diagnostic :=
    if urlMissing then
      [{ code := ct "MISSING_URL"
         severity := .warning
         recordId := some r.id
         message := CleanText.append kindLabel urlSuffix }]
    else []
  titleDiag ++ urlDiag

end CampCite.Vancouver.FormatCommon
