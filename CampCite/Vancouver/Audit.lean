import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.InText_Numbering
import CampCite.Vancouver.Sections.Ch01_Journals
import CampCite.Vancouver.Sections.Ch02_Books
import CampCite.Vancouver.Sections.Ch03_Conferences
import CampCite.Vancouver.Sections.Ch04_Reports
import CampCite.Vancouver.Sections.Ch05_Theses
import CampCite.Vancouver.Sections.Ch07_Patents
import CampCite.Vancouver.Sections.Ch08_Newspapers
import CampCite.Vancouver.Sections.Ch09_Maps
import CampCite.Vancouver.Sections.Ch10_Legal
import CampCite.Vancouver.Sections.Ch11_Forthcoming
import CampCite.Vancouver.Sections.Ch12_MeetingPapers
import CampCite.Vancouver.Sections.Ch13_PersonalComm
import CampCite.Vancouver.Sections.Ch14_Preprints
import CampCite.Vancouver.Sections.Ch15_Audiovisual
import CampCite.Vancouver.Sections.Ch18_ElectronicDisk
import CampCite.Vancouver.Sections.Ch22_OnlineBooks
import CampCite.Vancouver.Sections.Ch23_OnlineJournals
import CampCite.Vancouver.Sections.Ch24_DatasetsSoftware
import CampCite.Vancouver.Sections.Ch25_Websites
import CampCite.Vancouver.Sections.Ch26_BlogsEmail

namespace CampCite.Vancouver.Audit

open CampCite.Core
open CampCite.Vancouver.FormatText

def unsupportedDiagnostic (r : VancouverRecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.vancouverSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := concatCleanLinear
      [ct "Vancouver section '", sid, ct "' is unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

def commonRecordDiags (r : VancouverRecord) : List Diagnostic :=
  let idDiag :=
    if CleanText.isBlank r.id then
      [missingDiag "EMPTY_RECORD_ID" "Record ID must not be empty or blank." r.id]
    else []
  let dateDiag :=
    if !r.date.isValid then
      [missingDiag "INVALID_DATE" "Date fields fail calendar validity bounds." r.id]
    else []
  let updatedDiag :=
    match r.updatedDate with
    | some ud =>
      if !ud.isValid then
        [missingDiag "INVALID_UPDATED_DATE" "Updated date fails calendar validity bounds." r.id]
      else []
    | none => []
  let accessedDiag :=
    match r.accessedDate with
    | some acc =>
      if !acc.isValid then
        [missingDiag "INVALID_ACCESSED_DATE" "Accessed date fails calendar validity bounds." r.id]
      else []
    | none => []
  let eventDiag :=
    match r.eventDate with
    | some ed =>
      if !ed.isValid then
        [missingDiag "INVALID_EVENT_DATE" "Event date fails calendar validity bounds." r.id]
      else []
    | none => []
  let creatorDiag :=
    if hasBlankCreator r.creators || hasBlankCreator r.editors || hasBlankCreator r.translators then
      [missingDiag "EMPTY_CREATOR_NAME" "Contributor name must not be empty or blank." r.id]
    else []
  let locDiag :=
    match r.locator with
    | some l =>
      if !l.isValid then
        [missingDiag "INVALID_LOCATOR" "Record locator is empty, zero, or has an inverted range." r.id]
      else []
    | none => []
  idDiag ++ dateDiag ++ updatedDiag ++ accessedDiag ++ eventDiag ++ creatorDiag ++ locDiag

def diagnoseSection (nr : VancouverRecord) : List Diagnostic :=
  match nr.vancouverSection with
  | .ch01_journal => Sections.Ch01_Journals.diagnoseJournal nr
  | .ch02_book => Sections.Ch02_Books.diagnoseBook nr
  | .ch02_book_chapter => Sections.Ch02_Books.diagnoseBookChapter nr
  | .ch02_edited_book => Sections.Ch02_Books.diagnoseEditedBook nr
  | .ch03_conference_proceedings => Sections.Ch03_Conferences.diagnoseConferenceProceedings nr
  | .ch03_conference_paper => Sections.Ch03_Conferences.diagnoseConferencePaper nr
  | .ch04_report => Sections.Ch04_Reports.diagnoseReport nr
  | .ch05_thesis => Sections.Ch05_Theses.diagnoseThesis nr
  | .ch07_patent => Sections.Ch07_Patents.diagnosePatent nr
  | .ch08_newspaper => Sections.Ch08_Newspapers.diagnoseNewspaper nr
  | .ch09_map => Sections.Ch09_Maps.diagnoseMap nr
  | .ch10_legal => Sections.Ch10_Legal.diagnoseLegal nr
  | .ch11_forthcoming => Sections.Ch11_Forthcoming.diagnoseForthcoming nr
  | .ch12_meeting_paper => Sections.Ch12_MeetingPapers.diagnoseMeetingPaper nr
  | .ch13_personal_comm => Sections.Ch13_PersonalComm.diagnosePersonalComm nr
  | .ch14_preprint => Sections.Ch14_Preprints.diagnosePreprint nr
  | .ch15_audiovisual => Sections.Ch15_Audiovisual.diagnoseAudiovisual nr
  | .ch18_electronic_disk => Sections.Ch18_ElectronicDisk.diagnoseElectronicDisk nr
  | .ch22_online_book => Sections.Ch22_OnlineBooks.diagnoseOnlineBook nr
  | .ch22_online_book_chapter => Sections.Ch22_OnlineBooks.diagnoseOnlineBookChapter nr
  | .ch23_online_journal => Sections.Ch23_OnlineJournals.diagnoseOnlineJournal nr
  | .ch24_dataset => Sections.Ch24_DatasetsSoftware.diagnoseDataset nr
  | .ch24_software => Sections.Ch24_DatasetsSoftware.diagnoseSoftware nr
  | .ch25_website => Sections.Ch25_Websites.diagnoseWebsite nr
  | .ch25_website_part => Sections.Ch25_Websites.diagnoseWebsitePart nr
  | .ch26_blog => Sections.Ch26_BlogsEmail.diagnoseBlog nr
  | .ch26_email_list => Sections.Ch26_BlogsEmail.diagnoseEmailList nr
  | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]

def diagnoseRecord (r : VancouverRecord) : List Diagnostic :=
  if r.vancouverSection.isRefused then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    diagnoseSection nr ++ commonRecordDiags nr

def diagnoseClusterWithIndex (idx : VancouverDocIndex) (c : CitationCluster) : List Diagnostic :=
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
    let secondaryDiag :=
      match item.secondaryOf with
      | some _ =>
        [missingDiag "UNSUPPORTED_SECONDARY_CITATION"
          "Vancouver style does not support secondary citations; cite the source consulted directly."
          item.recordId]
      | none => []
    let invalidLocDiag :=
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
    let quoteLocDiag :=
      if c.mode == .quote && !hasValidLocator then
        [missingDiag "QUOTE_MISSING_LOCATOR"
          "Direct quotation citation should include a page or section locator."
          item.recordId .warning]
      else []
    unknownDiag ++ secondaryDiag ++ invalidLocDiag ++ quoteLocDiag
  emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List VancouverRecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map VancouverRecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        missingDiag "DUPLICATE_RECORD_ID" "Duplicate record ID in VancouverDocument." b :: go (b :: rest)
      else go (b :: rest)
  go sorted

def diagnoseDocumentWithIndex (idx : VancouverDocIndex) (doc : VancouverDocument) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  doc.clusters.flatMap (diagnoseClusterWithIndex idx)

def computeVerdict (doc : VancouverDocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.vancouverSection.isRefused) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end CampCite.Vancouver.Audit
