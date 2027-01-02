import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.SecI_Numbering
import CampCite.IEEE.Sections.II_A_Blogs
import CampCite.IEEE.Sections.II_B_Books
import CampCite.IEEE.Sections.II_C_Conferences
import CampCite.IEEE.Sections.II_D_Course
import CampCite.IEEE.Sections.II_E_Datasets
import CampCite.IEEE.Sections.II_F_Handbooks
import CampCite.IEEE.Sections.II_G_Lectures
import CampCite.IEEE.Sections.II_H_Legal
import CampCite.IEEE.Sections.II_I_Manuals
import CampCite.IEEE.Sections.II_J_News
import CampCite.IEEE.Sections.II_K_OnlineVideo
import CampCite.IEEE.Sections.II_L_Patent
import CampCite.IEEE.Sections.II_M_Periodicals
import CampCite.IEEE.Sections.II_N_Reports
import CampCite.IEEE.Sections.II_O_Software
import CampCite.IEEE.Sections.II_P_Standards
import CampCite.IEEE.Sections.II_Q_Theses
import CampCite.IEEE.Sections.II_R_USGovernment
import CampCite.IEEE.Sections.II_S_Unpublished
import CampCite.IEEE.Sections.II_T_Websites

namespace CampCite.IEEE.Audit

open CampCite.Core
open CampCite.IEEE.FormatText

def unsupportedDiagnostic (r : IEEERecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.ieeeSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := concatCleanLinear
      [ct "IEEE section '", sid, ct "' is unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

def commonRecordDiags (r : IEEERecord) : List Diagnostic :=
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
  let accessedDiag :=
    match r.accessedDate with
    | some acc =>
      if !acc.isValid then
        [missingDiag "INVALID_ACCESSED_DATE" "Accessed date fails calendar validity bounds." r.id]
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
  idDiag ++ dateDiag ++ confDateDiag ++ accessedDiag ++ creatorDiag ++ locDiag

def diagnoseSection (nr : IEEERecord) : List Diagnostic :=
  match nr.ieeeSection with
  | .secII_A_blog => Sections.II_A_Blogs.diagnoseBlog nr
  | .secII_B_book => Sections.II_B_Books.diagnoseBook nr
  | .secII_B_book_chapter => Sections.II_B_Books.diagnoseBookChapter nr
  | .secII_C_presented => Sections.II_C_Conferences.diagnosePresented nr
  | .secII_C_proceedings => Sections.II_C_Conferences.diagnoseProceedings nr
  | .secII_C_online_paper => Sections.II_C_Conferences.diagnoseOnlinePaper nr
  | .secII_D_course => Sections.II_D_Course.diagnoseCourse nr
  | .secII_D_coursepack => Sections.II_D_Course.diagnoseCoursepack nr
  | .secII_E_dataset => Sections.II_E_Datasets.diagnoseDataset nr
  | .secII_F_handbook => Sections.II_F_Handbooks.diagnoseHandbook nr
  | .secII_G_lecture_notes => Sections.II_G_Lectures.diagnoseLectureNotes nr
  | .secII_G_lecture_online => Sections.II_G_Lectures.diagnoseLectureOnline nr
  | .secII_H_case => Sections.II_H_Legal.diagnoseCase nr
  | .secII_H_law => Sections.II_H_Legal.diagnoseLaw nr
  | .secII_I_manual_print => Sections.II_I_Manuals.diagnoseManualPrint nr
  | .secII_I_manual_online => Sections.II_I_Manuals.diagnoseManualOnline nr
  | .secII_J_news => Sections.II_J_News.diagnoseNews nr
  | .secII_K_online_video => Sections.II_K_OnlineVideo.diagnoseOnlineVideo nr
  | .secII_L_patent => Sections.II_L_Patent.diagnosePatent nr
  | .secII_L_patent_online => Sections.II_L_Patent.diagnosePatentOnline nr
  | .secII_M_periodical => Sections.II_M_Periodicals.diagnosePeriodical nr
  | .secII_M_virtual_journal => Sections.II_M_Periodicals.diagnoseVirtualJournal nr
  | .secII_N_report => Sections.II_N_Reports.diagnoseReport nr
  | .secII_O_software => Sections.II_O_Software.diagnoseSoftware nr
  | .secII_P_standard => Sections.II_P_Standards.diagnoseStandard nr
  | .secII_Q_thesis => Sections.II_Q_Theses.diagnoseThesis nr
  | .secII_R_us_government => Sections.II_R_USGovernment.diagnoseUSGovernment nr
  | .secII_S_private_comm => Sections.II_S_Unpublished.diagnosePrivateComm nr
  | .secII_S_unpublished => Sections.II_S_Unpublished.diagnoseUnpublished nr
  | .secII_S_preprint_arxiv => Sections.II_S_Unpublished.diagnosePreprintArxiv nr
  | .secII_T_website => Sections.II_T_Websites.diagnoseWebsite nr
  | .secII_T_social_media => Sections.II_T_Websites.diagnoseSocialMedia nr
  | _ => [unsupportedDiagnostic nr]

def diagnoseRecord (r : IEEERecord) : List Diagnostic :=
  if r.ieeeSection.isRefused then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    diagnoseSection nr ++ commonRecordDiags nr

def diagnoseClusterWithIndex (idx : IEEEDocIndex) (c : CitationCluster) : List Diagnostic :=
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
          "IEEE style does not support secondary 'cited in' citations; cite the source consulted directly."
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
          "Direct quotation citation should include a page, paragraph, or section locator."
          item.recordId .warning]
      else []
    unknownDiag ++ secondaryDiag ++ invalidLocDiag ++ quoteLocDiag
  emptyClusterDiag ++ itemDiags

def hasDuplicateIds (records : List IEEERecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map IEEERecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        missingDiag "DUPLICATE_RECORD_ID" "Duplicate record ID in IEEEDocument." b :: go (b :: rest)
      else go (b :: rest)
  go sorted

def diagnoseDocumentWithIndex (idx : IEEEDocIndex) (doc : IEEEDocument) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  doc.records.flatMap diagnoseRecord ++
  doc.clusters.flatMap (diagnoseClusterWithIndex idx)

def computeVerdict (doc : IEEEDocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.ieeeSection.isRefused) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end CampCite.IEEE.Audit
