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
import CampCite.CTR13.Sections.G16_Protocols_Guidelines
import CampCite.CTR13.Sections.G17_Scientific_Technical
import CampCite.CTR13.Sections.G18_Maps
import CampCite.CTR13.Sections.G19a_Art_Images
import CampCite.CTR13.Sections.G19b_Figures_Photos_Media
import CampCite.CTR13.Sections.G20_Performances
import CampCite.CTR13.Sections.G21_Audio
import CampCite.CTR13.Sections.G22a_Films_TV
import CampCite.CTR13.Sections.G22b_OnlineVideo_Broadcast
import CampCite.CTR13.Sections.G23_Software_Games
import CampCite.CTR13.Sections.G24_Websites_Blogs_Wikis
import CampCite.CTR13.Sections.G25_Public_Comms
import CampCite.CTR13.Sections.G26_Social_Media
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
  | .g08 _ | .g10 _ | .g11 _ | .g13
  | .g17 .g17_5 | .g17 .g17_6 | .g19 .g19_5 => true
  | _ => false

private abbrev dateAccessedDiags (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) : List Diagnostic :=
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
  dateDiag ++ accessedInvalidDiag ++ accessedDiag ++ creatorDiag ++ locDiag

abbrev diagnoseCommon (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) (groupDiags : List Diagnostic) : List Diagnostic :=
  groupDiags ++ dateAccessedDiags strictAccessed requireAccessedForDoi r

def diagnoseRecord (strictAccessed : Bool) (r : CTRRecord) : List Diagnostic :=
  if r.ctrSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    let nr := FormatNormalize.normalizeOptionalFields r
    match nr.ctrSection with
    | .g01 sub =>
      diagnoseCommon strictAccessed false nr (Sections.G01.diagnose sub nr)
    | .g02 sub =>
      diagnoseCommon strictAccessed (Sections.G02.requireAccessedForDoi sub) nr (Sections.G02.diagnose sub nr)
    | .g03 sub =>
      diagnoseCommon strictAccessed (Sections.G03.requireAccessedForDoi sub) nr (Sections.G03.diagnose sub nr)
    | .g04 =>
      diagnoseCommon strictAccessed Sections.G04.requireAccessedForDoi nr (Sections.G04.diagnose nr)
    | .g05 sub =>
      diagnoseCommon strictAccessed (Sections.G05.requireAccessedForDoi sub) nr (Sections.G05.diagnose sub nr)
    | .g06 =>
      diagnoseCommon strictAccessed Sections.G06.requireAccessedForDoi nr (Sections.G06.diagnose nr)
    | .g07 sub =>
      match sub with
      | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 =>
        diagnoseCommon strictAccessed (Sections.G07a.requireAccessedForDoi sub) nr (Sections.G07a.diagnose sub nr)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G07b.requireAccessedForDoi sub) nr (Sections.G07b.diagnose sub nr)
    | .g08 sub =>
      diagnoseCommon strictAccessed (Sections.G08.requireAccessedForDoi sub nr) nr (Sections.G08.diagnose sub nr)
    | .g09 sub =>
      diagnoseCommon strictAccessed (Sections.G09.requireAccessedForDoi sub) nr (Sections.G09.diagnose sub nr)
    | .g10 sub =>
      match sub with
      | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 =>
        diagnoseCommon strictAccessed (Sections.G10b.requireAccessedForDoi sub) nr (Sections.G10b.diagnose sub nr)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G10a.requireAccessedForDoi sub) nr (Sections.G10a.diagnose sub nr)
    | .g11 sub =>
      diagnoseCommon strictAccessed (Sections.G11.requireAccessedForDoi sub) nr (Sections.G11.diagnose sub nr)
    | .g12 =>
      diagnoseCommon strictAccessed Sections.G12.requireAccessedForDoi nr (Sections.G12.diagnose nr)
    | .g13 =>
      diagnoseCommon strictAccessed Sections.G13.requireAccessedForDoi nr (Sections.G13.diagnose nr)
    | .g14 =>
      diagnoseCommon strictAccessed Sections.G14.requireAccessedForDoi nr (Sections.G14.diagnose nr)
    | .g15 => [unsupportedDiagnostic nr]
    | .g16 =>
      diagnoseCommon strictAccessed Sections.G16.requireAccessedForDoi nr (Sections.G16.diagnose nr)
    | .g17 sub =>
      diagnoseCommon strictAccessed (Sections.G17.requireAccessedForDoi sub) nr (Sections.G17.diagnose sub nr)
    | .g18 sub =>
      diagnoseCommon strictAccessed (Sections.G18.requireAccessedForDoi sub) nr (Sections.G18.diagnose sub nr)
    | .g19 sub =>
      match sub with
      | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 =>
        diagnoseCommon strictAccessed (Sections.G19a.requireAccessedForDoi sub) nr (Sections.G19a.diagnose sub nr)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G19b.requireAccessedForDoi sub) nr (Sections.G19b.diagnose sub nr)
    | .g20 sub =>
      diagnoseCommon strictAccessed (Sections.G20.requireAccessedForDoi sub) nr (Sections.G20.diagnose sub nr)
    | .g21 sub =>
      diagnoseCommon strictAccessed (Sections.G21.requireAccessedForDoi sub) nr (Sections.G21.diagnose sub nr)
    | .g22 sub =>
      match sub with
      | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 =>
        diagnoseCommon strictAccessed (Sections.G22b.requireAccessedForDoi sub) nr (Sections.G22b.diagnose sub nr)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G22a.requireAccessedForDoi sub) nr (Sections.G22a.diagnose sub nr)
    | .g23 sub =>
      diagnoseCommon strictAccessed (Sections.G23.requireAccessedForDoi sub) nr (Sections.G23.diagnose sub nr)
    | .g24 sub =>
      diagnoseCommon strictAccessed (Sections.G24.requireAccessedForDoi sub) nr (Sections.G24.diagnose sub nr)
    | .g25 sub =>
      diagnoseCommon strictAccessed (Sections.G25.requireAccessedForDoi sub) nr (Sections.G25.diagnose sub nr)
    | .g26 sub =>
      diagnoseCommon strictAccessed (Sections.G26.requireAccessedForDoi sub) nr (Sections.G26.diagnose sub nr)
    | .g27 _ => [unsupportedDiagnostic nr]
    | .g28 sub =>
      diagnoseCommon strictAccessed (Sections.G28.requireAccessedForDoi sub) nr (Sections.G28.diagnose sub nr)
    | .g29 =>
      diagnoseCommon strictAccessed Sections.G29.requireAccessedForDoi nr (Sections.G29.diagnose nr)
    | .g30 =>
      diagnoseCommon strictAccessed Sections.G30.requireAccessedForDoi nr (Sections.G30.diagnose nr)
    | .g31 =>
      diagnoseCommon strictAccessed Sections.G31.requireAccessedForDoi nr (Sections.G31.diagnose nr)
    | .g32 =>
      diagnoseCommon strictAccessed Sections.G32.requireAccessedForDoi nr (Sections.G32.diagnose nr)
    | .g33 sub =>
      diagnoseCommon strictAccessed (Sections.G33.requireAccessedForDoi sub) nr (Sections.G33.diagnose sub nr)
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
  doc.records.flatMap (diagnoseRecord doc.strictAccessedDate) ++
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
