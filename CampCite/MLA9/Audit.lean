import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch05_Formats
import CampCite.MLA9.Ch06_Disambiguate

namespace CampCite.MLA9.Audit

open CampCite.Core
open CampCite.MLA9.FormatText

def unsupportedDiagnostic (r : MLARecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.mlaSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := concatCleanLinear
      [ct "MLA 9th section '", sid, ct "' is explicitly unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

private def isBareAtHandle (raw : CleanText) : Bool :=
  let compact := raw.chars.filter (fun c => !isBlankChar c)
  !compact.isEmpty && compact.all (fun c => c == '@')

def secondContainerDiags (id : RecordId) (online : Bool) (c2Opt : Option MLAContainer) :
    List Diagnostic :=
  match c2Opt with
  | none => []
  | some c2 =>
    let dDate :=
      if !c2.date.isValid then
        [missingDiag "INVALID_SECOND_CONTAINER_DATE"
          "Second container date fails calendar validity bounds." id]
      else []
    let dAcc :=
      if online || c2.doi.isSome || c2.url.isSome then
        match c2.accessedDate with
        | some acc =>
          if !acc.isValid then
            [missingDiag "INVALID_ACCESSED_DATE"
              "Second container accessed date fails calendar validity bounds." id]
          else []
        | none => []
      else []
    let dContrib :=
      if hasBlankCreator c2.contributors then
        [missingDiag "EMPTY_CREATOR_NAME"
          "Second container contributor name must not be empty or blank." id]
      else []
    let dLoc :=
      match c2.locator with
      | some l =>
        if !l.isValid then
          [missingDiag "INVALID_LOCATOR"
            "Second container locator is empty, zero, or has an inverted range." id]
        else []
      | none => []
    dDate ++ dAcc ++ dContrib ++ dLoc

def commonRecordDiags (r : MLARecord) : List Diagnostic :=
  let idDiag :=
    if CleanText.isBlank r.id then
      [missingDiag "EMPTY_RECORD_ID" "Record ID must not be empty or blank." r.id]
    else []
  let dateDiag :=
    if !r.date.isValid then
      [missingDiag "INVALID_DATE" "Date fields fail calendar validity bounds." r.id]
    else []
  let origDateDiag :=
    match r.originalDate with
    | some od =>
      if !od.isValid then
        [missingDiag "INVALID_ORIGINAL_DATE"
          "Original publication date fails calendar validity bounds." r.id]
      else []
    | none => []
  let accessedDiag :=
    if hasOnlinePresence r then
      match r.accessedDate with
      | some acc =>
        if !acc.isValid then
          [missingDiag "INVALID_ACCESSED_DATE"
            "Accessed date fails calendar validity bounds." r.id]
        else []
      | none => []
    else []
  let creatorDiag :=
    if hasBlankCreator r.creators || hasBlankCreator r.editors ||
       hasBlankCreator r.translators || hasBlankCreator r.otherContributors then
      [missingDiag "EMPTY_CREATOR_NAME" "Contributor name must not be empty or blank." r.id]
    else []
  let locDiag :=
    match r.locator with
    | some l =>
      if !l.isValid then
        [missingDiag "INVALID_LOCATOR"
          "Record locator is empty, zero, or has an inverted range." r.id]
      else []
    | none => []
  let handleDiag :=
    if r.mlaSection == .ch05_100_social then
      match r.handle with
      | some h =>
        if isBareAtHandle h then
          [missingDiag "INVALID_HANDLE"
            "Social media handle must include a username after '@'." r.id]
        else []
      | none => []
    else []
  let aiAuthorWarn :=
    if r.mlaSection == .mla_ai && !r.creators.isEmpty then
      [missingDiag "AI_AUTHOR_DISCOURAGED"
        "MLA generative AI guidance recommends omitting the Author element and starting with Title of Source."
        r.id .warning]
    else []
  idDiag ++ dateDiag ++ origDateDiag ++ accessedDiag ++ creatorDiag ++
  locDiag ++ handleDiag ++ aiAuthorWarn ++
  secondContainerDiags r.id (hasOnlinePresence r) r.secondContainer

def diagnoseRecord (r : MLARecord) : List Diagnostic :=
  if r.mlaSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    let secDiags :=
      if nr.inTextOnly || nr.secondaryOnly then []
      else Ch05_Formats.diagnoseSection nr
    secDiags ++ commonRecordDiags nr

def diagnoseClusterWithLookup (lookup : RecordId → Option MLARecord) (c : CitationCluster) :
    List Diagnostic :=
  let emptyClusterDiag :=
    if c.items.isEmpty then
      [{ code := ct "EMPTY_CLUSTER", severity := .error, recordId := none,
         message := ct "Citation cluster must contain at least one citation item." }]
    else []
  let itemDiags := c.items.flatMap fun item =>
    let missingPrimary :=
      if (lookup item.recordId).isNone then
        [missingDiag "UNKNOWN_RECORD_ID" "Citation references an unknown record ID." item.recordId]
      else []
    let missingSecondary :=
      match item.secondaryOf with
      | some secId =>
        let unknownDiag :=
          if (lookup secId).isNone then
            [missingDiag "UNKNOWN_SECONDARY_ID"
              "Secondary 'qtd. in' reference points to an unknown record ID." secId]
          else []
        let selfRefDiag :=
          if secId == item.recordId then
            [missingDiag "SELF_SECONDARY_REFERENCE"
              "Secondary 'qtd. in' reference must not point to the same record ID." item.recordId]
          else []
        unknownDiag ++ selfRefDiag
      | none => []
    let invalidLocator :=
      match item.locator with
      | some l =>
        if !l.isValid then
          [missingDiag "INVALID_LOCATOR"
            "Citation locator is empty, zero, or has an inverted range." item.recordId]
        else []
      | none => []
    let hasValidLocator := match item.locator with
      | some l => l.isValid
      | none => false
    let quoteLocator :=
      if c.mode == .quote && !hasValidLocator then
        [missingDiag "QUOTE_MISSING_LOCATOR"
          "Direct quotation citation should include a page or section locator."
          item.recordId .warning]
      else []
    missingPrimary ++ missingSecondary ++ invalidLocator ++ quoteLocator
  emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List MLARecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map MLARecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        missingDiag "DUPLICATE_RECORD_ID" "Duplicate record ID in MLADocument." b :: go (b :: rest)
      else go (b :: rest)
  go sorted

def collidingShortTitleDiags (idx : MLADocIndex) : List Diagnostic :=
  idx.collidingShortTitleIds.map fun rid =>
    missingDiag "COLLIDING_SHORT_TITLE"
      "Multiple works by the same author share the same shortened title; provide distinct shortTitle values."
      rid .warning

def diagnoseDocumentWithIndex (idx : MLADocIndex) (doc : MLADocument) : List Diagnostic :=
  let clusterDiags := doc.clusters.flatMap (diagnoseClusterWithLookup idx.lookupRecord)
    |>.filter fun d =>
      !(d.code == ct "UNKNOWN_RECORD_ID" || d.code == ct "UNKNOWN_SECONDARY_ID") ||
      (d.recordId.map (fun rid => !idx.isDuplicateId rid)).getD true
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  clusterDiags ++
  collidingShortTitleDiags idx

def computeVerdict (doc : MLADocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.mlaSection.isUnsupported) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end CampCite.MLA9.Audit
