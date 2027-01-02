import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Sections.Ch14_Books
import CampCite.Chicago18.Sections.Ch14_Periodicals
import CampCite.Chicago18.Sections.Ch14_WebSocial
import CampCite.Chicago18.Sections.Ch14_PersonalAI
import CampCite.Chicago18.Sections.Ch14_Unpublished
import CampCite.Chicago18.Sections.Ch14_MediaRef
import CampCite.Chicago18.Sections.Ch14_LegalSecondary

namespace CampCite.Chicago18.Audit

open CampCite.Core
open CampCite.Chicago18.FormatText

def unsupportedDiagnostic (r : Chicago18Record) : Diagnostic :=
  let sid := match CleanText.ofString? r.chicagoSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := concatCleanLinear
      [ct "Chicago 18th section '", sid, ct "' is unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

def commonRecordDiags (r : Chicago18Record) : List Diagnostic :=
  let idDiag :=
    if CleanText.isBlank r.id then
      [missingDiag "EMPTY_RECORD_ID" "Record ID must not be empty or blank." r.id]
    else []
  let dateDiag :=
    if !r.date.isValid then
      [missingDiag "INVALID_DATE" "Date fields fail calendar validity bounds." r.id]
    else []
  let origDateDiag := match r.originalDate with
    | some od =>
      if !od.isValid then
        [missingDiag "INVALID_ORIGINAL_DATE" "Original publication date fails calendar validity bounds." r.id]
      else []
    | none => []
  let confDateDiag := match r.conferenceDate with
    | some cd =>
      if !cd.isValid then
        [missingDiag "INVALID_CONFERENCE_DATE" "Conference date fails calendar validity bounds." r.id]
      else []
    | none => []
  let accessedDiag := match r.accessedDate with
    | some acc =>
      if !acc.isValid then
        [missingDiag "INVALID_ACCESSED_DATE" "Accessed date fails calendar validity bounds." r.id]
      else []
    | none => []
  let creatorDiag :=
    if hasBlankCreator r.creators || hasBlankCreator r.editors ||
       hasBlankCreator r.translators || hasBlankCreator r.reviewedAuthor then
      [missingDiag "EMPTY_CREATOR_NAME" "Contributor name must not be empty or blank." r.id]
    else []
  let locDiag := match r.locator with
    | some l =>
      if !l.isValid then
        [missingDiag "INVALID_LOCATOR" "Record locator is empty, zero, or has an inverted range." r.id]
      else []
    | none => []
  idDiag ++ dateDiag ++ origDateDiag ++ confDateDiag ++ accessedDiag ++ creatorDiag ++ locDiag

def diagnoseSection (nr : Chicago18Record) : List Diagnostic :=
  match nr.chicagoSection with
  | .ch14_book | .ch14_ebook | .ch14_edited_book | .ch14_translated_book | .ch14_multivolume =>
    Sections.Ch14_Books.diagnoseBook nr
  | .ch14_book_chapter => Sections.Ch14_Books.diagnoseBookChapter nr
  | .ch14_journal | .ch14_magazine | .ch14_newspaper | .ch14_book_review =>
    Sections.Ch14_Periodicals.diagnosePeriodical nr
  | .ch14_website | .ch14_blog | .ch14_social =>
    Sections.Ch14_WebSocial.diagnoseWebSocial nr
  | .ch14_personal_comm => Sections.Ch14_PersonalAI.diagnosePersonalComm nr
  | .ch14_generative_ai => Sections.Ch14_PersonalAI.diagnoseGenAI nr
  | .ch14_thesis => Sections.Ch14_Unpublished.diagnoseThesis nr
  | .ch14_conference_paper => Sections.Ch14_Unpublished.diagnoseConferencePaper nr
  | .ch14_report => Sections.Ch14_Unpublished.diagnoseReport nr
  | .ch14_audiovisual | .ch14_dataset_software | .ch14_encyclopedia =>
    Sections.Ch14_MediaRef.diagnoseMediaRef nr
  | .ch14_legal_case => Sections.Ch14_LegalSecondary.diagnoseLegalCase nr
  | .ch14_statute => Sections.Ch14_LegalSecondary.diagnoseStatute nr
  | .ch14_secondary => Sections.Ch14_LegalSecondary.diagnoseSecondary nr
  | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]

def diagnoseRecord (r : Chicago18Record) : List Diagnostic :=
  if r.chicagoSection.isRefused then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    diagnoseSection nr ++ commonRecordDiags nr

def diagnoseClusterWithIndex (idx : ChicagoDocIndex) (c : CitationCluster) : List Diagnostic :=
  let emptyIdDiag :=
    if CleanText.isBlank c.id then
      [{ code := ct "EMPTY_CLUSTER_ID", severity := .error, recordId := none,
         message := ct "Citation cluster ID must not be empty or blank." }]
    else []
  let emptyClusterDiag :=
    if c.items.isEmpty then
      [{ code := ct "EMPTY_CLUSTER", severity := .error, recordId := none,
         message := ct "Citation cluster must contain at least one citation item." }]
    else []
  let itemDiags := c.items.flatMap fun item =>
    let unknownDiag :=
      if (idx.lookupRecord item.recordId).isNone && !idx.isDuplicateId item.recordId then
        [missingDiag "UNKNOWN_RECORD_ID" "Citation references an unknown record ID." item.recordId]
      else []
    let secondaryDiag := match item.secondaryOf with
      | some origId =>
        if origId == item.recordId then
          [missingDiag "SELF_SECONDARY_CITATION"
            "Secondary citation cannot reference itself as its original source." item.recordId]
        else if (idx.lookupRecord origId).isNone && !idx.isDuplicateId origId then
          [missingDiag "UNKNOWN_SECONDARY_RECORD_ID"
            "Secondary citation references an unknown original record ID." origId]
        else []
      | none => []
    let invalidLocDiag := match item.locator with
      | some l =>
        if !l.isValid then
          [missingDiag "INVALID_LOCATOR"
            "Citation locator is empty, zero, or has an inverted range." item.recordId]
        else []
      | none => []
    let invalidPrimLocDiag := match item.primaryLocator with
      | some l =>
        if !l.isValid then
          [missingDiag "INVALID_PRIMARY_LOCATOR"
            "Primary citation locator is empty, zero, or has an inverted range." item.recordId]
        else []
      | none => []
    let hasValidLocator := match item.locator with
      | some l => l.isValid
      | none => false
    let quoteLocDiag :=
      if c.mode == .quote && !hasValidLocator then
        [missingDiag "QUOTE_MISSING_LOCATOR"
          "Direct quotation citation should include a page, paragraph, or section locator."
          item.recordId .warning]
      else []
    unknownDiag ++ secondaryDiag ++ invalidLocDiag ++ invalidPrimLocDiag ++ quoteLocDiag
  emptyIdDiag ++ emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List Chicago18Record) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map Chicago18Record.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        missingDiag "DUPLICATE_RECORD_ID" "Duplicate record ID in Chicago18Document." b :: go (b :: rest)
      else go (b :: rest)
  go sorted

def overflowDiagnostics (idx : ChicagoDocIndex) : List Diagnostic :=
  idx.overflowGroupIds.map fun rid =>
    missingDiag "YEAR_SUFFIX_OVERFLOW"
      "More than 26 colliding author-year works cannot be disambiguated with a-z suffixes." rid

def diagnoseDocumentWithIndex (idx : ChicagoDocIndex) (doc : Chicago18Document) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  overflowDiagnostics idx ++
  doc.records.flatMap diagnoseRecord ++
  doc.clusters.flatMap (diagnoseClusterWithIndex idx)

def computeVerdict (doc : Chicago18Document) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.chicagoSection.isRefused) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end CampCite.Chicago18.Audit
