import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books
import CampCite.CTR13.Sections.G02_Periodicals
import CampCite.CTR13.Sections.G03_Conferences
import CampCite.CTR13.Sections.G04_Theses
import CampCite.CTR13.Sections.G05_Reviews
import CampCite.CTR13.Sections.G06_Interviews
import CampCite.CTR13.Sections.G07a_Lectures_VLE
import CampCite.CTR13.Sections.G07b_MOOCs_Boards
import CampCite.CTR13.Sections.G08_Repositories
import CampCite.CTR13.Sections.G09_Reports
import CampCite.CTR13.Sections.G10a_Parliament_Statutes
import CampCite.CTR13.Sections.G10b_Cases_Reports
import CampCite.CTR13.Sections.G11_EU_Legal
import CampCite.CTR13.Sections.G12_UN_Resolutions
import CampCite.CTR13.Sections.G13_Treaties
import CampCite.CTR13.Sections.G14_ICJ_Cases
import CampCite.CTR13.Sections.G15_USLegal
import CampCite.CTR13.Sections.G16_Protocols_Guidelines
import CampCite.CTR13.Sections.G17_Scientific_Technical
import CampCite.CTR13.Sections.G18_Maps
import CampCite.CTR13.Sections.G19a_Art_Images
import CampCite.CTR13.Sections.G19b_Figures_Photos_Media
import CampCite.CTR13.Sections.G19c_Design_Visual
import CampCite.CTR13.Sections.G20_Performances
import CampCite.CTR13.Sections.G21_Audio
import CampCite.CTR13.Sections.G22a_Films_TV
import CampCite.CTR13.Sections.G22b_OnlineVideo_Broadcast
import CampCite.CTR13.Sections.G23_Software_Games
import CampCite.CTR13.Sections.G24_Websites_Blogs_Wikis
import CampCite.CTR13.Sections.G25_Public_Comms
import CampCite.CTR13.Sections.G26_Social_Media
import CampCite.CTR13.Sections.G27_Genealogy
import CampCite.CTR13.Sections.G28_Archives
import CampCite.CTR13.Sections.G29_Unpublished
import CampCite.CTR13.Sections.G30_Student_Assignments
import CampCite.CTR13.Sections.G31_Confidential
import CampCite.CTR13.Sections.G32_Personal_Comms
import CampCite.CTR13.Sections.G33_AI
import CampCite.CTR13.Disambiguate

namespace CampCite.CTR13

open CampCite.Core
open CampCite.CTR13.FormatCommon

namespace Audit

def unsupportedDiagnostic (r : CTRRecord) : Diagnostic :=
  let sid := match CleanText.ofString? r.ctrSection.code with
    | some t => t
    | none => ct "unknown"
  { code := ct "UNSUPPORTED_SECTION"
    severity := .error
    recordId := some r.id
    message := CleanText.concat [ct "Section '", sid, ct "' is explicitly unsupported in this kernel."] }

private def hasBlankCreator (cs : List Contributor) : Bool :=
  cs.any fun c => match c with
    | .person p => CleanText.isBlank p.surname
    | .organisation o => CleanText.isBlank o.name

private def usesRecordLocator : CTRSection → Bool
  | .g01 .g1_6 | .g01 .g1_7b
  | .g02 _ | .g03 _ | .g05 _ | .g06
  | .g07 .g7_7 | .g07 .g7_8
  | .g08 _ | .g10 _ | .g11 _ | .g13 | .g15
  | .g17 .g17_5 | .g17 .g17_6 | .g19 .g19_5
  | .g25 .g25_4 | .g27 .g27_3 => true
  | _ => false

private abbrev dateAccessedDiags (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) : List Diagnostic :=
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
  let accessedInvalidDiag :=
    match r.accessedDate with
    | some acc =>
      if !acc.isValid then
        [{ code := ct "INVALID_ACCESSED_DATE", severity := .error, recordId := some r.id,
           message := ct "Accessed date fails calendar validity bounds." }]
      else []
    | none => []
  let accessedDiag :=
    let needsAcc :=
      (r.url.isSome && r.doi.isNone) ||
      r.date.requiresAccessedDate ||
      (requireAccessedForDoi && (r.doi.isSome || r.url.isSome))
    if needsAcc && r.accessedDate.isNone then
      let sev := if strictAccessed then Severity.error else Severity.warning
      [{ code := ct "MISSING_ACCESSED_DATE", severity := sev, recordId := some r.id,
         message := ct "Accessed date is recommended for URL-only or advance-online records." }]
    else []
  let creatorDiag :=
    if hasBlankCreator r.creators || hasBlankCreator r.editors then
      [{ code := ct "EMPTY_CREATOR_NAME", severity := .error, recordId := some r.id,
         message := ct "Creator or editor name must not be empty or blank." }]
    else []
  let locDiag :=
    if usesRecordLocator r.ctrSection then
      match r.locator with
      | some l =>
        if !l.isValid then
          [{ code := ct "INVALID_LOCATOR", severity := .error, recordId := some r.id,
             message := ct "Record locator is empty, zero, or has an inverted range." }]
        else []
      | none => []
    else []
  idDiag ++ dateDiag ++ accessedInvalidDiag ++ accessedDiag ++ creatorDiag ++ locDiag

abbrev diagnoseCommon (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) (groupDiags : List Diagnostic) : List Diagnostic :=
  groupDiags ++ dateAccessedDiags strictAccessed requireAccessedForDoi r

def diagnoseRecord (strictAccessed : Bool) (r : CTRRecord)
    (forceAccessedWithDoi : Bool := false) : List Diagnostic :=
  if r.ctrSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    let run (reqAcc : Bool) (groupDiags : List Diagnostic) : List Diagnostic :=
      diagnoseCommon strictAccessed (forceAccessedWithDoi || reqAcc) nr groupDiags
    match nr.ctrSection with
    | .g01 sub => run false (Sections.G01.diagnose sub nr)
    | .g02 sub => run (Sections.G02.requireAccessedForDoi sub) (Sections.G02.diagnose sub nr)
    | .g03 sub => run (Sections.G03.requireAccessedForDoi sub) (Sections.G03.diagnose sub nr)
    | .g04 => run Sections.G04.requireAccessedForDoi (Sections.G04.diagnose nr)
    | .g05 sub => run (Sections.G05.requireAccessedForDoi sub) (Sections.G05.diagnose sub nr)
    | .g06 => run Sections.G06.requireAccessedForDoi (Sections.G06.diagnose nr)
    | .g07 sub =>
      match sub with
      | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 =>
        run (Sections.G07a.requireAccessedForDoi sub) (Sections.G07a.diagnose sub nr)
      | _ =>
        run (Sections.G07b.requireAccessedForDoi sub) (Sections.G07b.diagnose sub nr)
    | .g08 sub => run (Sections.G08.requireAccessedForDoi sub nr) (Sections.G08.diagnose sub nr)
    | .g09 sub => run (Sections.G09.requireAccessedForDoi sub) (Sections.G09.diagnose sub nr)
    | .g10 sub =>
      match sub with
      | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 =>
        run (Sections.G10b.requireAccessedForDoi sub) (Sections.G10b.diagnose sub nr)
      | _ =>
        run (Sections.G10a.requireAccessedForDoi sub) (Sections.G10a.diagnose sub nr)
    | .g11 sub => run (Sections.G11.requireAccessedForDoi sub) (Sections.G11.diagnose sub nr)
    | .g12 => run Sections.G12.requireAccessedForDoi (Sections.G12.diagnose nr)
    | .g13 => run Sections.G13.requireAccessedForDoi (Sections.G13.diagnose nr)
    | .g14 => run Sections.G14.requireAccessedForDoi (Sections.G14.diagnose nr)
    | .g15 => run Sections.G15.requireAccessedForDoi (Sections.G15.diagnose nr)
    | .g16 => run Sections.G16.requireAccessedForDoi (Sections.G16.diagnose nr)
    | .g17 sub => run (Sections.G17.requireAccessedForDoi sub) (Sections.G17.diagnose sub nr)
    | .g18 sub => run (Sections.G18.requireAccessedForDoi sub) (Sections.G18.diagnose sub nr)
    | .g19 sub =>
      match sub with
      | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 =>
        run (Sections.G19a.requireAccessedForDoi sub) (Sections.G19a.diagnose sub nr)
      | .g19_5 | .g19_6a | .g19_6b | .g19_6c | .g19_7 | .g19_8
      | .g19_9 | .g19_10 | .g19_11 | .g19_12 | .g19_20 | .g19_21 =>
        run (Sections.G19b.requireAccessedForDoi sub) (Sections.G19b.diagnose sub nr)
      | _ =>
        run (Sections.G19c.requireAccessedForDoi sub) (Sections.G19c.diagnose sub nr)
    | .g20 sub => run (Sections.G20.requireAccessedForDoi sub) (Sections.G20.diagnose sub nr)
    | .g21 sub => run (Sections.G21.requireAccessedForDoi sub) (Sections.G21.diagnose sub nr)
    | .g22 sub =>
      match sub with
      | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 =>
        run (Sections.G22b.requireAccessedForDoi sub) (Sections.G22b.diagnose sub nr)
      | _ =>
        run (Sections.G22a.requireAccessedForDoi sub) (Sections.G22a.diagnose sub nr)
    | .g23 sub => run (Sections.G23.requireAccessedForDoi sub) (Sections.G23.diagnose sub nr)
    | .g24 sub => run (Sections.G24.requireAccessedForDoi sub) (Sections.G24.diagnose sub nr)
    | .g25 sub => run (Sections.G25.requireAccessedForDoi sub) (Sections.G25.diagnose sub nr)
    | .g26 sub => run (Sections.G26.requireAccessedForDoi sub) (Sections.G26.diagnose sub nr)
    | .g27 sub => run (Sections.G27.requireAccessedForDoi sub) (Sections.G27.diagnose sub nr)
    | .g28 sub => run (Sections.G28.requireAccessedForDoi sub) (Sections.G28.diagnose sub nr)
    | .g29 => run Sections.G29.requireAccessedForDoi (Sections.G29.diagnose nr)
    | .g30 => run Sections.G30.requireAccessedForDoi (Sections.G30.diagnose nr)
    | .g31 => run Sections.G31.requireAccessedForDoi (Sections.G31.diagnose nr)
    | .g32 => run Sections.G32.requireAccessedForDoi (Sections.G32.diagnose nr)
    | .g33 sub => run (Sections.G33.requireAccessedForDoi sub) (Sections.G33.diagnose sub nr)
    | .explicitlyUnsupported _ => [unsupportedDiagnostic nr]

def diagnoseClusterWithLookup (lookup : RecordId → Option CTRRecord) (c : CitationCluster) :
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
               message := ct "Secondary 'cited in' reference points to an unknown record ID." }]
          else []
        let selfRefDiag :=
          if secId == item.recordId then
            [{ code := ct "SELF_SECONDARY_REFERENCE", severity := .error, recordId := some item.recordId,
               message := ct "Secondary 'cited in' reference must not point to the same record ID." }]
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
           message := ct "Direct quotation citation should include a page or paragraph locator." }]
      else []
    missingPrimary ++ missingSecondary ++ invalidLocator ++ quoteLocator
  emptyClusterDiag ++ itemDiags

def diagnoseCluster (records : List CTRRecord) (c : CitationCluster) : List Diagnostic :=
  diagnoseClusterWithLookup (lookupRecord? records) c

def hasDuplicateIds (records : List CTRRecord) : List Diagnostic :=
  let sorted := mergeSort (fun a b => cmpCharList a.chars b.chars) (records.map CTRRecord.id)
  let rec go : List RecordId → List Diagnostic
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then
        { code := ct "DUPLICATE_RECORD_ID", severity := .error, recordId := some b,
          message := ct "Duplicate record ID in CitationDocument." } :: go (b :: rest)
      else
        go (b :: rest)
  go sorted

def overflowSuffixDiags (idx : DocIndex) : List Diagnostic :=
  idx.overflowGroupIds.map fun rid =>
    { code := ct "TOO_MANY_SAME_YEAR_WORKS"
      severity := .warning
      recordId := some rid
      message := ct "More than 26 works share the same author and year; suffixes beyond 'z' cannot be assigned." }

def diagnoseDocumentWithIndex (idx : DocIndex) (doc : CitationDocument) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  doc.records.flatMap (fun r => diagnoseRecord doc.strictAccessedDate r doc.forceAccessedWithDoi) ++
  doc.clusters.flatMap (diagnoseClusterWithLookup idx.lookupRecord) ++
  overflowSuffixDiags idx

def diagnoseDocument (doc : CitationDocument) : List Diagnostic :=
  let idx := buildDocIndex doc.records doc.clusters
  diagnoseDocumentWithIndex idx doc

def computeVerdict (doc : CitationDocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.ctrSection.isUnsupported) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end Audit

end CampCite.CTR13
