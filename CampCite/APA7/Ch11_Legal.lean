import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch11_LegalMatch

namespace CampCite.APA7.Ch11_Legal

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta
open CampCite.APA7.Ch11_LegalMatch

export Ch11_LegalMatch (
  extractEmbeddedYearChars
  extractEmbeddedYear
  extractEmbeddedYearNat
  textContainsYear
  legalCitationContainsYear
)

def legalTitleVerbatim (r : APARecord) : CleanText :=
  stripNonAbbrevTrailingDot (renderTitleSentence true r.title)

private def legislationCitationWithLocator (cit : CleanText) (loc : Option Locator) : CleanText :=
  let locTxt := match loc with
    | some l =>
      if l.isValid then
        let rendered := Title.trimCollapseClean l.renderInRef
        if rendered.isEmpty then CleanText.empty
        else if !cit.isEmpty &&
                containsWordBounded (toLowerAsciiList cit.chars) (toLowerAsciiList rendered.chars) then
          CleanText.empty
        else rendered
      else CleanText.empty
    | none => CleanText.empty
  if locTxt.isEmpty then cit
  else if cit.isEmpty then locTxt
  else CleanText.concat [cit, ct " ", locTxt]

def isHearingRecord (r : APARecord) : Bool :=
  r.apaSection == .ch11_8_leg_history &&
  (!(r.creators.filterMap Core.FormatNormalize.normalizeContributor?).isEmpty ||
   (r.containerTitle.bind (fun c => nonEmptyField? c.text)).isSome ||
   (r.genre.bind nonEmptyField?).isSome)

def constitutionBaseText (r : APARecord) : CleanText :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := stripNonAbbrevTrailingDot (legislationCitationWithLocator cit r.locator)
  if !title.isEmpty && !citOut.isEmpty then
    CleanText.concat [title, ct " ", citOut]
  else if !title.isEmpty then title
  else citOut

def legalInTextLabel (r : APARecord) : CleanText :=
  let fromShort := match r.shortTitle with
    | some st => stripNonAbbrevTrailingDot (renderTitleSentence true st)
    | none => CleanText.empty
  if !fromShort.isEmpty then fromShort
  else if r.apaSection == .ch11_6_constitutions then
    let base := constitutionBaseText r
    if !base.isEmpty then base else ct "Untitled"
  else if isHearingRecord r then
    let fromTitle := stripNonAbbrevTrailingDot
      (if r.titlePreserveCase then renderTitleSentence true r.title else renderTitleCase r.title)
    if !fromTitle.isEmpty then fromTitle
    else match r.legalCitation with
      | some lc => stripNonAbbrevTrailingDot lc
      | none => ct "Untitled"
  else
    let fromTitle := legalTitleVerbatim r
    if !fromTitle.isEmpty then fromTitle
    else match r.legalCitation with
      | some lc => stripNonAbbrevTrailingDot lc
      | none => ct "Untitled"

private def embeddedYearPriority (r : APARecord) (cit title : CleanText) : Option CleanText :=
  if r.apaSection == .ch11_5_legislation then
    match extractEmbeddedYear title with
    | some y => some y
    | none => extractEmbeddedYear cit
  else
    match extractEmbeddedYear cit with
    | some y => some y
    | none => extractEmbeddedYear title

def legalSortYear (r : APARecord) : Option Nat :=
  let cit := r.legalCitation.getD CleanText.empty
  let title := legalTitleVerbatim r
  (embeddedYearPriority r cit title).bind (fun y => extractEmbeddedYearNat y.chars)

/-- APA Ch. 11 in-text date: checks legislation title before citation and omits redundant year or `n.d.`. -/
def legalInTextDate (r : APARecord) (suffix : Option Char) : Option CleanText :=
  let label := legalInTextLabel r
  let rawYr : Option CleanText :=
    match r.date with
    | .noDate =>
      if r.apaSection == .ch11_6_constitutions then
        if suffix.isSome then some (FormatDates.dateWithSuffix .noDate suffix) else none
      else
        let cit := r.legalCitation.getD CleanText.empty
        match embeddedYearPriority r cit (legalTitleVerbatim r) with
        | some y => some (FormatDates.attachSuffix y false suffix)
        | none =>
          if r.legalCitation.isSome then
            if suffix.isSome then some (FormatDates.dateWithSuffix .noDate suffix) else none
          else some (FormatDates.dateWithSuffix .noDate suffix)
    | ds => some (FormatDates.dateWithSuffix ds suffix)
  match rawYr with
  | none => none
  | some yr =>
    if r.apaSection == .ch11_5_legislation && suffix.isNone && textContainsYear label.chars yr.chars then
      none
    else some yr

private def assembleLegalReference (title cit sep : CleanText)
    (parenParts : List CleanText) (r : APARecord) : List APASegment :=
  let trans := translatedTitleText r
  let headBase :=
    if !title.isEmpty then
      let titleWithTrans := CleanText.append title trans
      if cit.isEmpty then titleWithTrans
      else CleanText.concat [titleWithTrans, sep, cit]
    else cit
  let filteredParen := parenParts.filter (fun t => !t.isEmpty)
  let withParen :=
    if filteredParen.isEmpty then headBase
    else CleanText.concat [headBase, ct " (", CleanText.intercalate (ct " ") filteredParen, ct ")"]
  let body := if withParen.isEmpty then [] else [.plain (appendPeriodSafe withParen)]
  body ++ availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb

private def formatCaseDate (unreported : Bool) (ds : DateStatus) (suffix : Option Char) : CleanText :=
  if unreported then
    match ds with
    | .published d | .advanceOnline d =>
      if d.endYear.isSome then FormatDates.dateWithSuffix ds suffix
      else
        let base := FormatDates.formatMonthDayYear d
        let withCirca := if d.circa then CleanText.append (ct "ca. ") base else base
        FormatDates.attachSuffix withCirca false suffix
    | other => FormatDates.dateWithSuffix other suffix
  else FormatDates.dateWithSuffix ds suffix

/-- APA §11.4 case law: roman reference with US Bluebook + UK/HK/CN/AU/EU/CA adaptations. -/
def formatCase (r : APARecord) (suffix : Option Char) : List APASegment :=
  let caseName := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let unreported := isUnreportedCaseCitation cit.chars
  let keepFullDate := unreported && match r.date with
    | .published d | .advanceOnline d => d.month.isSome
    | _ => false
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      match embeddedYearPriority r cit caseName with
      | some y => if suffix.isSome then FormatDates.attachSuffix y false suffix else CleanText.empty
      | none =>
        if cit.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => formatCaseDate unreported ds suffix
  let finalYr :=
    if !rawYr.isEmpty && suffix.isNone && !keepFullDate &&
       (match extractEmbeddedYearChars rawYr.chars with
        | some yrCs => legalCitationContainsYear cit.chars yrCs
        | none => false) then
      CleanText.empty
    else rawYr
  let courtTxt := match r.court with
    | some c => if courtIsEncoded c.chars cit.chars then CleanText.empty else c
    | none => CleanText.empty
  assembleLegalReference caseName cit (ct ", ") [courtTxt, finalYr] r

/-- APA §11.5 legislation: roman reference with US Bluebook + UK/HK/CN/AU/EU/CA adaptations. -/
def formatLegislation (r : APARecord) (suffix : Option Char) : List APASegment :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := legislationCitationWithLocator cit r.locator
  let sep := match citOut.chars.head? with
    | some '(' | some '[' | some '（' => ct " "
    | _ => ct ", "
  let combined := CleanText.concat [title, ct " ", cit]
  let isUsCode := isUsCodeCitation cit.chars
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      match embeddedYearPriority r cit title with
      | some y =>
        if suffix.isSome || isUsCode then FormatDates.attachSuffix y false suffix
        else CleanText.empty
      | none =>
        if cit.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let finalYr :=
    if !rawYr.isEmpty && suffix.isNone && !isUsCode && textContainsYear combined.chars rawYr.chars then
      CleanText.empty
    else rawYr
  let jurTxt := match r.jurisdiction with
    | some j => if jurisdictionIsObvious j.chars combined.chars then CleanText.empty else j
    | none => CleanText.empty
  assembleLegalReference title citOut sep [jurTxt, finalYr] r

/-- APA §11.6 federal and state constitutions: roman reference, omits `(n.d.)`. -/
def formatConstitution (r : APARecord) (suffix : Option Char) : List APASegment :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := stripNonAbbrevTrailingDot (legislationCitationWithLocator cit r.locator)
  let statusNote : CleanText :=
    match (match r.genre with | some g => some g | none => r.partLabel).bind nonEmptyField? with
    | some s => stripOuterPairClean '(' ')' s
    | none => CleanText.empty
  let yrTxt : CleanText :=
    match r.date with
    | .noDate =>
      if suffix.isSome then FormatDates.dateWithSuffix .noDate suffix else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let finalYr :=
    if !yrTxt.isEmpty && suffix.isNone && !statusNote.isEmpty &&
       textContainsYear statusNote.chars yrTxt.chars then
      CleanText.empty
    else yrTxt
  assembleLegalReference title citOut (ct " ") [statusNote, finalYr] r

/-- APA §11.7 administrative regulations and executive orders: roman reference, full date when month present. -/
def formatAdminReg (r : APARecord) (suffix : Option Char) : List APASegment :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := stripNonAbbrevTrailingDot (legislationCitationWithLocator cit r.locator)
  let sep := match citOut.chars.head? with
    | some '(' | some '[' | some '（' => ct " "
    | _ => ct ", "
  let combined := CleanText.concat [title, ct " ", cit]
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      match embeddedYearPriority r cit title with
      | some y => if suffix.isSome then FormatDates.attachSuffix y false suffix else CleanText.empty
      | none =>
        if citOut.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => formatCaseDate true ds suffix
  let jurTxt := match r.jurisdiction with
    | some j => if jurisdictionIsObvious j.chars combined.chars then CleanText.empty else j
    | none => CleanText.empty
  let extraNote : CleanText := match r.genre.bind nonEmptyField? with
    | some g => stripOuterPairClean '(' ')' g
    | none => CleanText.empty
  let trans := translatedTitleText r
  let headBase :=
    if !title.isEmpty then
      let titleWithTrans := CleanText.append title trans
      if citOut.isEmpty then titleWithTrans
      else CleanText.concat [titleWithTrans, sep, citOut]
    else citOut
  let filteredParen := [jurTxt, rawYr].filter (fun t => !t.isEmpty)
  let withFirstParen :=
    if headBase.isEmpty then CleanText.empty
    else if filteredParen.isEmpty then headBase
    else CleanText.concat [headBase, ct " (", CleanText.intercalate (ct " ") filteredParen, ct ")"]
  let withExtraParen :=
    if withFirstParen.isEmpty || extraNote.isEmpty then withFirstParen
    else CleanText.concat [withFirstParen, ct " (", extraNote, ct ")"]
  let body := if withExtraParen.isEmpty then [] else [.plain (appendPeriodSafe withExtraParen)]
  body ++ availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb

private def formatLegHearingBody (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := stripNonAbbrevTrailingDot (renderTitleSentence r.titlePreserveCase r.title)
  let trans := translatedTitleText r
  let commTxt : CleanText :=
    match r.containerTitle.bind (fun c => nonEmptyField? (stripTrailingCommasClean c.text)) with
    | some c => stripNonAbbrevTrailingDot c
    | none => CleanText.empty
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := stripNonAbbrevTrailingDot (legislationCitationWithLocator cit r.locator)
  let yrTxt : CleanText :=
    match r.date with
    | .noDate =>
      if suffix.isSome then FormatDates.dateWithSuffix .noDate suffix else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let creatorNames := r.creators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  let testimonyNote : CleanText :=
    if !creatorNames.isEmpty then
      CleanText.append (ct "testimony of ") (joinNaturalNamesAPA creatorNames)
    else
      match r.genre.bind nonEmptyField? with
      | some g => stripOuterPairClean '(' ')' g
      | none => CleanText.empty
  let midParts := [commTxt, citOut].filter (fun t => !t.isEmpty)
  let yrParen := if yrTxt.isEmpty then CleanText.empty else CleanText.concat [ct " (", yrTxt, ct ")"]
  let testParen :=
    if testimonyNote.isEmpty then CleanText.empty else CleanText.concat [ct " (", testimonyNote, ct ")"]
  let parenStr := CleanText.append yrParen testParen
  if !titleTxt.isEmpty then
    let titleSegs : List APASegment :=
      if trans.isEmpty then [.italic titleTxt] else [.italic titleTxt, .plain trans]
    let midStr :=
      if midParts.isEmpty then CleanText.empty
      else CleanText.append (ct ", ") (CleanText.intercalate (ct ", ") midParts)
    let tailStr := CleanText.append midStr parenStr
    if tailStr.isEmpty then appendTerminalPeriodSegs titleSegs
    else titleSegs ++ [.plain (appendPeriodSafe tailStr)]
  else
    let fullStr := CleanText.append (CleanText.intercalate (ct ", ") midParts) parenStr
    if fullStr.isEmpty then [] else [.plain (appendPeriodSafe fullStr)]

private def formatLegBillBody (r : APARecord) (suffix : Option Char) : List APASegment :=
  let title := legalTitleVerbatim r
  let cit := r.legalCitation.getD CleanText.empty
  let citOut := stripNonAbbrevTrailingDot (legislationCitationWithLocator cit r.locator)
  let sep := match citOut.chars.head? with
    | some '(' | some '[' | some '（' => ct " "
    | _ => ct ", "
  let rawYr : CleanText :=
    match r.date with
    | .noDate =>
      match embeddedYearPriority r cit title with
      | some y => if suffix.isSome then FormatDates.attachSuffix y false suffix else CleanText.empty
      | none =>
        if citOut.isEmpty || suffix.isSome then FormatDates.dateWithSuffix .noDate suffix
        else CleanText.empty
    | ds => FormatDates.dateWithSuffix ds suffix
  let trans := translatedTitleText r
  let headBase :=
    if !title.isEmpty then
      let titleWithTrans := CleanText.append title trans
      if citOut.isEmpty then titleWithTrans
      else CleanText.concat [titleWithTrans, sep, citOut]
    else citOut
  let withParen :=
    if headBase.isEmpty then CleanText.empty
    else if rawYr.isEmpty then headBase
    else CleanText.concat [headBase, ct " (", rawYr, ct ")"]
  if withParen.isEmpty then [] else [.plain (appendPeriodSafe withParen)]

/-- APA §11.8 legislative materials: hearings/testimony (italic title) vs unenacted bills (roman). -/
def formatLegHistory (r : APARecord) (suffix : Option Char) : List APASegment :=
  let body :=
    if isHearingRecord r then formatLegHearingBody r suffix
    else formatLegBillBody r suffix
  body ++ availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb

def diagnoseCase (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_CASE_NAME" "Case law requires a case name or legal citation." r.id]
  else []

def diagnoseLegislation (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_LEGISLATION_TITLE" "Legislation requires a title or legal citation." r.id]
  else []

def diagnoseConstitution (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_CONSTITUTION_CITATION" "Constitution requires a title or legal citation." r.id]
  else []

def diagnoseAdminReg (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_REGULATION_TITLE" "Administrative regulation requires a title or legal citation." r.id]
  else []

def diagnoseLegHistory (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_LEGISLATIVE_TITLE" "Legislative material requires a title or legal citation." r.id]
  else []

end CampCite.APA7.Ch11_Legal
