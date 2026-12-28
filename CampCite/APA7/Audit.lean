import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon
import CampCite.APA7.Ch09_Sort
import CampCite.APA7.Ch08_Disambiguate
import CampCite.APA7.Ch10_Periodicals
import CampCite.APA7.Ch10_Books
import CampCite.APA7.Ch10_Chapters
import CampCite.APA7.Ch10_Reports
import CampCite.APA7.Ch10_Conferences
import CampCite.APA7.Ch10_Theses
import CampCite.APA7.Ch10_Preprints
import CampCite.APA7.Ch10_DataSoftware
import CampCite.APA7.Ch10_Audiovisual
import CampCite.APA7.Ch10_SocialWeb
import CampCite.APA7.Ch11_Legal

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

private def isAsciiAlnum (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def hasDoubleChar (ch : Char) : List Char → Bool
  | a :: b :: rest => (a == ch && b == ch) || hasDoubleChar ch (b :: rest)
  | _ => false

private def stripArxivInputPrefix (cs : List Char) : List Char :=
  let low := cs.map Title.asciiToLower
  let prefixes := ["https://arxiv.org/abs/", "http://arxiv.org/abs/", "arxiv:", "arxiv "].map String.toList
  match prefixes.find? (fun p => listHasPrefix low p) with
  | some p => (cs.drop p.length).dropWhile isUnicodeWhitespace
  | none => cs

private def isValidArxivId (raw : CleanText) : Bool :=
  let trimmed := (raw.chars.dropWhile isUnicodeWhitespace).reverse.dropWhile isUnicodeWhitespace |>.reverse
  let bare := stripArxivInputPrefix trimmed
  !bare.isEmpty &&
  bare.all (fun c => isAsciiAlnum c || c == '.' || c == '-' || c == '/') &&
  bare.any isAsciiDigit &&
  bare.head? != some '.' && bare.head? != some '/' &&
  bare.getLast? != some '.' && bare.getLast? != some '/' &&
  !hasDoubleChar '.' bare && !hasDoubleChar '/' bare

private def isBareAtHandle (raw : CleanText) : Bool :=
  let compact := raw.chars.filter (fun c => !isUnicodeWhitespace c)
  !compact.isEmpty && compact.all (fun c => c == '@')

def rawFieldDiags (r : APARecord) : List Diagnostic :=
  let arxivDiag :=
    if r.apaSection == .ch10_8_preprint then
      match r.arxivId with
      | some aid =>
        if !isValidArxivId aid then
          [{ code := ct "INVALID_ARXIV_ID", severity := .error, recordId := some r.id,
             message := ct "Preprint arXiv ID is empty, prefix-only, or malformed." }]
        else []
      | none => []
    else []
  let handleDiag :=
    if r.apaSection == .ch10_15_social then
      match r.handle with
      | some h =>
        if isBareAtHandle h then
          [{ code := ct "INVALID_HANDLE", severity := .error, recordId := some r.id,
             message := ct "Social media handle must include a username after '@'." }]
        else []
      | none => []
    else []
  arxivDiag ++ handleDiag

def commonRecordDiags (r : APARecord) : List Diagnostic :=
  let idDiag :=
    if CleanText.isBlank r.id then
      [{ code := ct "EMPTY_RECORD_ID", severity := .error, recordId := some r.id,
         message := ct "Record ID must not be empty or blank." }]
    else []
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
  idDiag ++ dateDiag ++ origDateDiag ++ accessedDiag ++ creatorDiag ++ locDiag

def diagnoseSection (nr : APARecord) : List Diagnostic :=
  match nr.apaSection with
  | .ch10_1_journal => Ch10_Periodicals.diagnoseJournal nr
  | .ch10_1_magazine | .ch10_1_newspaper | .ch10_1_blog => Ch10_Periodicals.diagnosePeriodical nr
  | .ch10_2_book | .ch10_2_reference_work => Ch10_Books.diagnose nr
  | .ch10_3_chapter => Ch10_Chapters.diagnose nr
  | .ch10_4_report | .ch10_4_standard | .ch10_4_press_release => Ch10_Reports.diagnose nr
  | .ch10_5_proceedings | .ch10_5_presentation => Ch10_Conferences.diagnose nr
  | .ch10_6_published | .ch10_6_unpublished => Ch10_Theses.diagnose nr
  | .ch10_7_review | .ch10_8_preprint | .ch10_8_manuscript => Ch10_Preprints.diagnose nr
  | .ch10_9_dataset | .ch10_10_software | .ch10_10_app
  | .ch10_10_ai_chat | .ch10_10_ai_tool => Ch10_DataSoftware.diagnose nr
  | .ch10_12_film | .ch10_12_tv_episode | .ch10_13_podcast
  | .ch10_13_podcast_episode | .ch10_14_video => Ch10_Audiovisual.diagnose nr
  | .ch10_15_social => Ch10_SocialWeb.diagnoseSocial nr
  | .ch10_16_webpage | .ch09_other => Ch10_SocialWeb.diagnoseWebOrOther nr
  | .ch11_4_case => Ch11_Legal.diagnoseCase nr
  | .ch11_5_legislation => Ch11_Legal.diagnoseLegislation nr
  | .ch10_11_test_scale | .ch11_6_constitutions
  | .ch11_7_admin_reg | .ch11_8_leg_history
  | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]

def diagnoseRecord (r : APARecord) : List Diagnostic :=
  if r.apaSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    let secDiags := if nr.inTextOnly then [] else diagnoseSection nr ++ rawFieldDiags r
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
  let clusterDiags := doc.clusters.flatMap (diagnoseClusterWithLookup idx.lookupRecord)
    |>.filter fun d =>
      !(d.code == ct "UNKNOWN_RECORD_ID" || d.code == ct "UNKNOWN_SECONDARY_ID") ||
      (d.recordId.map (fun rid => !idx.isDuplicateId rid)).getD true
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  clusterDiags ++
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
