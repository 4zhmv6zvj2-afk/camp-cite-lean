import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.UNSW_Sort
import CampCite.HarvardAU.UNSW_Disambiguate
import CampCite.HarvardAU.UNSW_Books
import CampCite.HarvardAU.UNSW_Journals
import CampCite.HarvardAU.UNSW_Reports
import CampCite.HarvardAU.UNSW_Theses
import CampCite.HarvardAU.UNSW_News
import CampCite.HarvardAU.UNSW_Web
import CampCite.HarvardAU.UNSW_SocialMedia
import CampCite.HarvardAU.UNSW_Audiovisual
import CampCite.HarvardAU.UNSW_Conferences
import CampCite.HarvardAU.UNSW_AI
import CampCite.HarvardAU.Fallback_AGPS6_Conferences
import CampCite.HarvardAU.Fallback_AGPS6_Datasets
import CampCite.HarvardAU.Fallback_AGPS6_Standards
import CampCite.HarvardAU.Fallback_AGPS6_Other
import CampCite.HarvardAU.Fallback_APA_Ch10_Preprints
import CampCite.HarvardAU.Fallback_APA_Ch10_Software
import CampCite.HarvardAU.Fallback_AGLC_Ch02_Cases
import CampCite.HarvardAU.Fallback_AGLC_Ch03_Legislation

namespace CampCite.HarvardAU

open CampCite.Core
open CampCite.HarvardAU.FormatCommon

namespace Audit

def unsupportedDiagnostic (r : HarvardAURecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.harvardSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := CleanText.concat
      [ct "Harvard (Australian / UNSW) section '", sid, ct "' is unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

def commonRecordDiags (r : HarvardAURecord) : List Diagnostic :=
  let idDiag :=
    if CleanText.isBlank r.id then
      [missingDiag "EMPTY_RECORD_ID" "Record ID must not be empty or blank." r.id]
    else []
  let dateDiag :=
    if !r.date.isValid then
      [missingDiag "INVALID_DATE" "Date fields fail calendar validity bounds." r.id]
    else []
  let confDateDiag :=
    match r.conferenceDate with
    | some cd =>
      if !cd.isValid then
        [missingDiag "INVALID_CONFERENCE_DATE" "Conference date fails calendar validity bounds." r.id]
      else []
    | none => []
  let accessedInvalidDiag :=
    match r.accessedDate with
    | some acc =>
      if !acc.isValid then
        [missingDiag "INVALID_ACCESSED_DATE" "Accessed date fails calendar validity bounds." r.id]
      else []
    | none => []
  let hasArxivFallbackUrl :=
    r.harvardSection == .apa_preprint &&
    (r.arxivId.bind Fallback_APA_Ch10_Preprints.normalizeArxivIdUNSW).isSome
  let needsAccessed :=
    (r.doi.isNone && (r.url.isSome || hasArxivFallbackUrl)) ||
    (r.isDynamicWeb && r.doi.isSome)
  let accessedMissingDiag :=
    if !r.inTextOnly && !r.secondaryOnly && needsAccessed && r.accessedDate.isNone then
      [missingDiag "MISSING_ACCESSED_DATE"
        "Accessed date is expected for URL-only, arXiv-fallback, or dynamic DOI sources in UNSW Harvard." r.id .warning]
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
        [missingDiag "INVALID_LOCATOR" "Record locator is empty, zero, or has an inverted range." r.id]
      else []
    | none => []
  idDiag ++ dateDiag ++ confDateDiag ++ accessedInvalidDiag ++
    accessedMissingDiag ++ creatorDiag ++ locDiag

def diagnoseSection (nr : HarvardAURecord) : List Diagnostic :=
  match nr.harvardSection with
  | .unsw_journal => UNSW_Journals.diagnoseJournal nr
  | .unsw_book => UNSW_Books.diagnoseBook nr
  | .unsw_book_chapter => UNSW_Books.diagnoseBookChapter nr
  | .unsw_report => UNSW_Reports.diagnoseReport nr
  | .unsw_thesis => UNSW_Theses.diagnoseThesis nr
  | .unsw_newspaper => UNSW_News.diagnoseNewspaper nr
  | .unsw_webpage => UNSW_Web.diagnoseWebpage nr
  | .unsw_social_media => UNSW_SocialMedia.diagnoseSocialMedia nr
  | .unsw_film | .unsw_tv_program | .unsw_tv_episode
  | .unsw_online_video | .unsw_podcast => UNSW_Audiovisual.diagnoseAudiovisual nr
  | .unsw_conference_unpublished => UNSW_Conferences.diagnoseConferenceUnpublished nr
  | .unsw_ai_tool | .unsw_ai_chat => UNSW_AI.diagnoseAi nr
  | .agps6_conference_published => Fallback_AGPS6_Conferences.diagnoseConferencePublished nr
  | .agps6_dataset => Fallback_AGPS6_Datasets.diagnoseDataset nr
  | .agps6_standard => Fallback_AGPS6_Standards.diagnoseStandard nr
  | .agps6_other => Fallback_AGPS6_Other.diagnoseOther nr
  | .apa_preprint => Fallback_APA_Ch10_Preprints.diagnosePreprint nr
  | .apa_software | .apa_mobile_app => Fallback_APA_Ch10_Software.diagnoseSoftware nr
  | .aglc_case => Fallback_AGLC_Ch02_Cases.diagnoseCase nr
  | .aglc_legislation => Fallback_AGLC_Ch03_Legislation.diagnoseLegislation nr
  | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]

def diagnoseRecord (r : HarvardAURecord) : List Diagnostic :=
  if r.harvardSection.isRefused then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    let secDiags := if nr.inTextOnly || nr.secondaryOnly then [] else diagnoseSection nr
    secDiags ++ commonRecordDiags nr

def diagnoseClusterWithLookup (lookup : RecordId → Option HarvardAURecord) (c : CitationCluster) :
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
              "Secondary 'cited in' reference points to an unknown record ID." secId]
          else []
        let selfRefDiag :=
          if secId == item.recordId then
            [missingDiag "SELF_SECONDARY_REFERENCE"
              "Secondary 'cited in' reference must not point to the same record ID." item.recordId]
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
    let invalidPrimaryLocator :=
      match item.primaryLocator with
      | some l =>
        if !l.isValid then
          [missingDiag "INVALID_LOCATOR"
            "Primary citation locator is empty, zero, or has an inverted range." item.recordId]
        else []
      | none => []
    let hasValidLocator := match item.locator with
      | some l => l.isValid
      | none => false
    let quoteLocator :=
      if c.mode == .quote && !hasValidLocator then
        [missingDiag "QUOTE_MISSING_LOCATOR"
          "Direct quotation citation should include a page, paragraph, or section locator."
          item.recordId .warning]
      else []
    missingPrimary ++ missingSecondary ++ invalidLocator ++ invalidPrimaryLocator ++ quoteLocator
  emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List HarvardAURecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map HarvardAURecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        missingDiag "DUPLICATE_RECORD_ID" "Duplicate record ID in HarvardAUDocument." b :: go (b :: rest)
      else go (b :: rest)
  go sorted

def overflowSuffixDiags (idx : HarvardAUDocIndex) : List Diagnostic :=
  idx.overflowGroupIds.map fun rid =>
    missingDiag "TOO_MANY_SAME_YEAR_WORKS"
      "More than 26 works share the same author and year; suffixes beyond 'z' cannot be assigned."
      rid .warning

def diagnoseDocumentWithIndex (idx : HarvardAUDocIndex) (doc : HarvardAUDocument) :
    List Diagnostic :=
  let clusterDiags := doc.clusters.flatMap (diagnoseClusterWithLookup idx.lookupRecord)
    |>.filter fun d =>
      !(d.code == ct "UNKNOWN_RECORD_ID" || d.code == ct "UNKNOWN_SECONDARY_ID") ||
      (d.recordId.map (fun rid => !idx.isDuplicateId rid)).getD true
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  clusterDiags ++
  overflowSuffixDiags idx

def computeVerdict (doc : HarvardAUDocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.harvardSection.isRefused) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end Audit

end CampCite.HarvardAU
