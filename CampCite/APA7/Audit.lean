import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon
import CampCite.APA7.Ch09_Sort
import CampCite.APA7.Ch08_Disambiguate
import CampCite.APA7.Ch10_Periodicals
import CampCite.APA7.Ch10_Books

namespace CampCite.APA7

open CampCite.Core
open CampCite.APA7.FormatCommon

namespace Audit

def unsupportedDiagnostic (r : APARecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.apaSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := CleanText.concat [ct "APA 7th section '", sid, ct "' is explicitly unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

def commonRecordDiags (r : APARecord) : List Diagnostic :=
  let dateDiag :=
    if !r.date.isValid then
      [{ code := ct "INVALID_DATE", severity := .error, recordId := some r.id,
         message := ct "Date fields fail calendar validity bounds." }]
    else []
  let origDateDiag :=
    match r.originalDate with
    | some od =>
      if !od.isValid then
        [{ code := ct "INVALID_ORIGINAL_DATE", severity := .error, recordId := some r.id,
           message := ct "Original publication date fails calendar validity bounds." }]
      else []
    | none => []
  -- APA 7th §9.16: accessedDate is ignored unless isDynamicWeb = true (non-interference).
  let accessedDiag :=
    if r.isDynamicWeb then
      match r.accessedDate with
      | some acc =>
        if !acc.isValid then
          [{ code := ct "INVALID_ACCESSED_DATE", severity := .error, recordId := some r.id,
             message := ct "Retrieved date fails calendar validity bounds." }]
        else []
      | none => []
    else []
  let creatorDiag :=
    if hasBlankCreator r.creators || hasBlankCreator r.editors ||
       hasBlankCreator r.translators || hasBlankCreator r.otherContributors then
      [{ code := ct "EMPTY_CREATOR_NAME", severity := .error, recordId := some r.id,
         message := ct "Contributor name must not be empty or blank." }]
    else []
  let locDiag :=
    match r.locator with
    | some l =>
      if !l.isValid then
        [{ code := ct "INVALID_LOCATOR", severity := .error, recordId := some r.id,
           message := ct "Record locator is empty, zero, or has an inverted range." }]
      else []
    | none => []
  dateDiag ++ origDateDiag ++ accessedDiag ++ creatorDiag ++ locDiag

def diagnoseRecord (r : APARecord) : List Diagnostic :=
  if r.apaSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    let secDiags :=
      if nr.inTextOnly then []
      else match nr.apaSection with
        | .ch10_1_journal => Ch10_Periodicals.diagnose nr
        | .ch10_2_book => Ch10_Books.diagnose nr
        | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]
    secDiags ++ commonRecordDiags nr

def diagnoseClusterWithLookup (lookup : RecordId → Option APARecord) (c : CitationCluster) :
    List Diagnostic :=
  let emptyClusterDiag :=
    if c.items.isEmpty then
      [{ code := ct "EMPTY_CLUSTER", severity := .error, recordId := none,
         message := ct "Citation cluster must contain at least one citation item." }]
    else []
  let itemDiags := c.items.flatMap fun item =>
    let missingPrimary :=
      if (lookup item.recordId).isNone then
        [{ code := ct "UNKNOWN_RECORD_ID", severity := .error, recordId := some item.recordId,
           message := ct "Citation references an unknown record ID." }]
      else []
    let missingSecondary :=
      match item.secondaryOf with
      | some secId =>
        let unknownDiag :=
          if (lookup secId).isNone then
            [{ code := ct "UNKNOWN_SECONDARY_ID", severity := .error, recordId := some secId,
               message := ct "Secondary 'as cited in' reference points to an unknown record ID." }]
          else []
        let selfRefDiag :=
          if secId == item.recordId then
            [{ code := ct "SELF_SECONDARY_REFERENCE", severity := .error, recordId := some item.recordId,
               message := ct "Secondary 'as cited in' reference must not point to the same record ID." }]
          else []
        unknownDiag ++ selfRefDiag
      | none => []
    let invalidLocator :=
      match item.locator with
      | some l =>
        if !l.isValid then
          [{ code := ct "INVALID_LOCATOR", severity := .error, recordId := some item.recordId,
             message := ct "Citation locator is empty, zero, or has an inverted range." }]
        else []
      | none => []
    let hasValidLocator := match item.locator with
      | some l => l.isValid
      | none => false
    let quoteLocator :=
      if c.mode == .quote && !hasValidLocator then
        [{ code := ct "QUOTE_MISSING_LOCATOR", severity := .warning, recordId := some item.recordId,
           message := ct "Direct quotation citation should include a page, paragraph, or section locator." }]
      else []
    missingPrimary ++ missingSecondary ++ invalidLocator ++ quoteLocator
  emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List APARecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map APARecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        { code := ct "DUPLICATE_RECORD_ID", severity := .error, recordId := some b,
          message := ct "Duplicate record ID in APADocument." } :: go (b :: rest)
      else
        go (b :: rest)
  go sorted

def overflowSuffixDiags (idx : APADocIndex) : List Diagnostic :=
  idx.overflowGroupIds.map fun rid =>
    { code := ct "TOO_MANY_SAME_YEAR_WORKS"
      severity := .warning
      recordId := some rid
      message := ct "More than 26 works share the same author and year; suffixes beyond 'z' cannot be assigned." }

def diagnoseDocumentWithIndex (idx : APADocIndex) (doc : APADocument) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  doc.clusters.flatMap (diagnoseClusterWithLookup idx.lookupRecord) ++
  overflowSuffixDiags idx

def computeVerdict (doc : APADocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.apaSection.isUnsupported) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end Audit

end CampCite.APA7
