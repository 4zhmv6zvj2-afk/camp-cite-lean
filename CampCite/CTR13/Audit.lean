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

private abbrev dateAccessedDiags (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) : List Diagnostic :=
  let dateDiag :=
    if !r.date.isValid then
      [{ code := ct "INVALID_DATE", severity := .error, recordId := some r.id,
         message := ct "Date fields fail calendar validity bounds." }]
    else []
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
  dateDiag ++ accessedDiag

abbrev diagnoseCommon (strictAccessed : Bool) (requireAccessedForDoi : Bool)
    (r : CTRRecord) (groupDiags : List Diagnostic) : List Diagnostic :=
  groupDiags ++ dateAccessedDiags strictAccessed requireAccessedForDoi r

def diagnoseRecord (strictAccessed : Bool) (r : CTRRecord) : List Diagnostic :=
  if r.ctrSection.isUnsupported then
    [unsupportedDiagnostic r]
  else
    match r.ctrSection with
    | .g01 sub =>
      diagnoseCommon strictAccessed false r (Sections.G01.diagnose sub r)
    | .g02 sub =>
      diagnoseCommon strictAccessed (Sections.G02.requireAccessedForDoi sub) r (Sections.G02.diagnose sub r)
    | .g03 sub =>
      diagnoseCommon strictAccessed (Sections.G03.requireAccessedForDoi sub) r (Sections.G03.diagnose sub r)
    | .g04 =>
      diagnoseCommon strictAccessed Sections.G04.requireAccessedForDoi r (Sections.G04.diagnose r)
    | .g05 sub =>
      diagnoseCommon strictAccessed (Sections.G05.requireAccessedForDoi sub) r (Sections.G05.diagnose sub r)
    | .g06 =>
      diagnoseCommon strictAccessed Sections.G06.requireAccessedForDoi r (Sections.G06.diagnose r)
    | .g07 sub =>
      match sub with
      | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 =>
        diagnoseCommon strictAccessed (Sections.G07a.requireAccessedForDoi sub) r (Sections.G07a.diagnose sub r)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G07b.requireAccessedForDoi sub) r (Sections.G07b.diagnose sub r)
    | .g08 sub =>
      diagnoseCommon strictAccessed (Sections.G08.requireAccessedForDoi sub r) r (Sections.G08.diagnose sub r)
    | .g09 sub =>
      diagnoseCommon strictAccessed (Sections.G09.requireAccessedForDoi sub) r (Sections.G09.diagnose sub r)
    | .g10 sub =>
      match sub with
      | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 =>
        diagnoseCommon strictAccessed (Sections.G10b.requireAccessedForDoi sub) r (Sections.G10b.diagnose sub r)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G10a.requireAccessedForDoi sub) r (Sections.G10a.diagnose sub r)
    | .g11 sub =>
      diagnoseCommon strictAccessed (Sections.G11.requireAccessedForDoi sub) r (Sections.G11.diagnose sub r)
    | .g12 =>
      diagnoseCommon strictAccessed Sections.G12.requireAccessedForDoi r (Sections.G12.diagnose r)
    | .g13 =>
      diagnoseCommon strictAccessed Sections.G13.requireAccessedForDoi r (Sections.G13.diagnose r)
    | .g14 =>
      diagnoseCommon strictAccessed Sections.G14.requireAccessedForDoi r (Sections.G14.diagnose r)
    | .g15 => [unsupportedDiagnostic r]
    | .g16 =>
      diagnoseCommon strictAccessed Sections.G16.requireAccessedForDoi r (Sections.G16.diagnose r)
    | .g17 sub =>
      diagnoseCommon strictAccessed (Sections.G17.requireAccessedForDoi sub) r (Sections.G17.diagnose sub r)
    | .g18 sub =>
      diagnoseCommon strictAccessed (Sections.G18.requireAccessedForDoi sub) r (Sections.G18.diagnose sub r)
    | .g19 sub =>
      match sub with
      | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 =>
        diagnoseCommon strictAccessed (Sections.G19a.requireAccessedForDoi sub) r (Sections.G19a.diagnose sub r)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G19b.requireAccessedForDoi sub) r (Sections.G19b.diagnose sub r)
    | .g20 sub =>
      diagnoseCommon strictAccessed (Sections.G20.requireAccessedForDoi sub) r (Sections.G20.diagnose sub r)
    | .g21 sub =>
      diagnoseCommon strictAccessed (Sections.G21.requireAccessedForDoi sub) r (Sections.G21.diagnose sub r)
    | .g22 sub =>
      match sub with
      | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 =>
        diagnoseCommon strictAccessed (Sections.G22b.requireAccessedForDoi sub) r (Sections.G22b.diagnose sub r)
      | _ =>
        diagnoseCommon strictAccessed (Sections.G22a.requireAccessedForDoi sub) r (Sections.G22a.diagnose sub r)
    | .g23 sub =>
      diagnoseCommon strictAccessed (Sections.G23.requireAccessedForDoi sub) r (Sections.G23.diagnose sub r)
    | .g24 sub =>
      diagnoseCommon strictAccessed (Sections.G24.requireAccessedForDoi sub) r (Sections.G24.diagnose sub r)
    | .g25 sub =>
      diagnoseCommon strictAccessed (Sections.G25.requireAccessedForDoi sub) r (Sections.G25.diagnose sub r)
    | .g26 sub =>
      diagnoseCommon strictAccessed (Sections.G26.requireAccessedForDoi sub) r (Sections.G26.diagnose sub r)
    | .g27 _ => [unsupportedDiagnostic r]
    | .g28 sub =>
      diagnoseCommon strictAccessed (Sections.G28.requireAccessedForDoi sub) r (Sections.G28.diagnose sub r)
    | .g29 =>
      diagnoseCommon strictAccessed Sections.G29.requireAccessedForDoi r (Sections.G29.diagnose r)
    | .g30 =>
      diagnoseCommon strictAccessed Sections.G30.requireAccessedForDoi r (Sections.G30.diagnose r)
    | .g31 =>
      diagnoseCommon strictAccessed Sections.G31.requireAccessedForDoi r (Sections.G31.diagnose r)
    | .g32 =>
      diagnoseCommon strictAccessed Sections.G32.requireAccessedForDoi r (Sections.G32.diagnose r)
    | .g33 sub =>
      diagnoseCommon strictAccessed (Sections.G33.requireAccessedForDoi sub) r (Sections.G33.diagnose sub r)
    | .explicitlyUnsupported _ => [unsupportedDiagnostic r]

def diagnoseCluster (records : List CTRRecord) (c : CitationCluster) : List Diagnostic :=
  c.items.flatMap fun item =>
    let missingPrimary :=
      if (lookupRecord? records item.recordId).isNone then
        [{ code := ct "UNKNOWN_RECORD_ID", severity := .error, recordId := some item.recordId,
           message := ct "Citation references an unknown record ID." }]
      else []
    let missingSecondary :=
      match item.secondaryOf with
      | some secId =>
        if (lookupRecord? records secId).isNone then
          [{ code := ct "UNKNOWN_SECONDARY_ID", severity := .error, recordId := some secId,
             message := ct "Secondary 'cited in' reference points to an unknown record ID." }]
        else []
      | none => []
    let quoteLocator :=
      if c.mode == .quote && item.locator.isNone then
        [{ code := ct "QUOTE_MISSING_LOCATOR", severity := .warning, recordId := some item.recordId,
           message := ct "Direct quotation citation should include a page or paragraph locator." }]
      else []
    missingPrimary ++ missingSecondary ++ quoteLocator

def hasDuplicateIds (records : List CTRRecord) : List Diagnostic :=
  let rec go (seen : List RecordId) : List CTRRecord → List Diagnostic
    | [] => []
    | r :: rs =>
      if seen.contains r.id then
        { code := ct "DUPLICATE_RECORD_ID", severity := .error, recordId := some r.id,
          message := ct "Duplicate record ID in CitationDocument." } :: go seen rs
      else
        go (r.id :: seen) rs
  go [] records

def diagnoseDocument (doc : CitationDocument) : List Diagnostic :=
  hasDuplicateIds doc.records ++
  doc.records.flatMap (diagnoseRecord doc.strictAccessedDate) ++
  doc.clusters.flatMap (diagnoseCluster doc.records)

def computeVerdict (doc : CitationDocument) (diags : List Diagnostic) : Verdict :=
  if doc.records.any (fun r => r.ctrSection.isUnsupported) then
    .refused
  else if diags.any (fun d => d.severity == .error) then
    .needsInput
  else
    .ready

end Audit

end CampCite.CTR13
