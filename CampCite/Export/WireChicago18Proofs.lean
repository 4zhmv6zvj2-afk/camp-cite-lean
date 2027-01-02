import CampCite.Chicago18.Plan
import CampCite.CTR13.Section
import CampCite.APA7.Section
import CampCite.HarvardAU.Section
import CampCite.IEEE.Section
import CampCite.Vancouver.Section
import CampCite.MLA9.Section
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireCodecChicago18
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.Chicago18
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeChicago18Section_encodeChicago18Section (sec : Chicago18Section)
    (hValid : validChicago18Section sec = true) :
    decodeChicago18Section (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validChicago18Section, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [Chicago18Section.code, decodeChicago18Section, reqClean_of_clean, bind_ok,
      hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

private theorem reqChicago18SectionField_of_some (kvs : List (String × JsonVal))
    (sec : Chicago18Section) (h : objField? kvs "section" = some (.jstr sec.code))
    (hValid : validChicago18Section sec = true) :
    reqChicago18SectionField kvs "section" = .ok sec := by
  unfold reqChicago18SectionField
  rw [h]
  exact decodeChicago18Section_encodeChicago18Section sec hValid

private theorem optOptWorkTitleFieldChicago18_of_map (kvs : List (String × JsonVal)) (k : String)
    (wtOpt : Option WorkTitle) (hLim : optTitleWithinLimitChicago18 wtOpt = true)
    (h : objField? kvs k = wtOpt.map encodeWorkTitle) :
    optOptWorkTitleFieldChicago18 kvs k = .ok wtOpt := by
  unfold optOptWorkTitleFieldChicago18
  rw [h]
  cases wtOpt with
  | none => rfl
  | some wt =>
    simp only [optTitleWithinLimitChicago18, decide_eq_true_eq] at hLim
    simp only [Option.map_some, encodeWorkTitle]
    have hRt := decodeWorkTitle_encodeWorkTitle wt hLim
    simp only [encodeWorkTitle] at hRt
    rw [hRt]
    rfl

private theorem chicago18RecordFields_lookup (r : Chicago18Record) :
    let kvs := optFields (encodeChicago18RecordFields r)
    checkAllowedKeys chicago18RecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.chicagoSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "originalDate" = r.originalDate.map encodePartialDate ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "shortTitle" = r.shortTitle.map encodeWorkTitle ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "reviewedWorkTitle" = r.reviewedWorkTitle.map encodeWorkTitle ∧
    objField? kvs "reviewedAuthor" = (if r.reviewedAuthor.isEmpty then none else some (.jarr (r.reviewedAuthor.map encodeContributor))) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "series" = r.series.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "totalVolumes" = r.totalVolumes.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "chapterNumber" = r.chapterNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = r.publisherPlace.map (fun t => .jstr t.val) ∧
    objField? kvs "institution" = r.institution.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceName" = r.conferenceName.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceLocation" = r.conferenceLocation.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceDate" = r.conferenceDate.map encodePartialDate ∧
    objField? kvs "reportNumber" = r.reportNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "version" = r.version.map (fun t => .jstr t.val) ∧
    objField? kvs "genre" = r.genre.map (fun t => .jstr t.val) ∧
    objField? kvs "medium" = r.medium.map (fun t => .jstr t.val) ∧
    objField? kvs "handle" = r.handle.map (fun t => .jstr t.val) ∧
    objField? kvs "platform" = r.platform.map (fun t => .jstr t.val) ∧
    objField? kvs "legalCitation" = r.legalCitation.map (fun t => .jstr t.val) ∧
    objField? kvs "court" = r.court.map (fun t => .jstr t.val) ∧
    objField? kvs "jurisdiction" = r.jurisdiction.map (fun t => .jstr t.val) ∧
    objField? kvs "originalSource" = r.originalSource.map (fun t => .jstr t.val) ∧
    objField? kvs "note" = r.note.map (fun t => .jstr t.val) ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields chicago18RecordAllowedKeys (encodeChicago18RecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeChicago18RecordFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeChicago18Record_encodeChicago18Record (r : Chicago18Record)
    (hRec : validChicago18RecordForWire r = true) :
    decodeChicago18Record (encodeChicago18Record r) = .ok r := by
  simp only [validChicago18RecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validChicago18Section r.chicagoSection = true := hRec.1.1.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.1.1.2
  have hShortLim : optTitleWithinLimitChicago18 r.shortTitle = true := hRec.1.1.2
  have hRevLim : optTitleWithinLimitChicago18 r.reviewedWorkTitle = true := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hEtAl, hDate, hOrigD, hAcc, hTitle, hTPres,
        hShort, hCont, hRevT, hRevA, hEdn, hSer, hVol, hTVol, hIss, hChap, hLoc, hPub,
        hPlace, hInst, hConfN, hConfL, hConfD, hRep, hVer, hGenre, hMed, hHandle, hPlat,
        hLeg, hCourt, hJur, hOrigS, hNote, hDoi, hUrl⟩ := chicago18RecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeChicago18RecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hContVal : optCleanField (optFields (encodeChicago18RecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeChicago18Record encodeChicago18Record
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqChicago18SectionField_of_some _ r.chicagoSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "originalDate" r.originalDate hOrigD,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optOptWorkTitleFieldChicago18_of_map _ "shortTitle" r.shortTitle hShortLim hShort,
    hContVal,
    optOptWorkTitleFieldChicago18_of_map _ "reviewedWorkTitle" r.reviewedWorkTitle hRevLim hRevT,
    optContributorsField_of_ite _ "reviewedAuthor" r.reviewedAuthor hRevA,
    optCleanField_of_map _ "edition" r.edition hEdn,
    optCleanField_of_map _ "series" r.series hSer,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "totalVolumes" r.totalVolumes hTVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "chapterNumber" r.chapterNumber hChap,
    optLocatorField_of_map _ r.locator hLoc,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    optCleanField_of_map _ "publisherPlace" r.publisherPlace hPlace,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "conferenceName" r.conferenceName hConfN,
    optCleanField_of_map _ "conferenceLocation" r.conferenceLocation hConfL,
    optPartialDateField_of_map _ "conferenceDate" r.conferenceDate hConfD,
    optCleanField_of_map _ "reportNumber" r.reportNumber hRep,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "genre" r.genre hGenre,
    optCleanField_of_map _ "medium" r.medium hMed,
    optCleanField_of_map _ "handle" r.handle hHandle,
    optCleanField_of_map _ "platform" r.platform hPlat,
    optCleanField_of_map _ "legalCitation" r.legalCitation hLeg,
    optCleanField_of_map _ "court" r.court hCourt,
    optCleanField_of_map _ "jurisdiction" r.jurisdiction hJur,
    optCleanField_of_map _ "originalSource" r.originalSource hOrigS,
    optCleanField_of_map _ "note" r.note hNote,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeChicago18DocumentVal_encodeChicago18Document (doc : Chicago18Document)
    (hRecsValid : doc.records.all validChicago18RecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeChicago18DocumentVal (encodeChicago18Document doc) = .ok doc := by
  rcases doc with ⟨sys, recs, cls⟩
  have hRecs : decodeList "records" decodeChicago18Record
      (.jarr (recs.map encodeChicago18Record)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeChicago18Record_encodeChicago18Record r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  have hSys : ChicagoSystem.parse sys.code = some sys := by cases sys <;> rfl
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeChicago18Document, decodeChicago18DocumentVal, reqObj, checkAllowedKeys, objField?,
    hSys, hRecs, hCls, hNotGt, bind_ok]

theorem decodeChicago18DocumentJson_encodeChicago18DocumentJson (b : JsonBounds)
    (doc : Chicago18Document) (hBounds : withinChicago18WireBounds b doc = true) :
    decodeChicago18DocumentJson b (encodeChicago18DocumentJson doc) = .ok doc := by
  simp only [withinChicago18WireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeChicago18DocumentJson encodeChicago18DocumentJson
  rw [parseJson_printJson b (encodeChicago18Document doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeChicago18DocumentVal_encodeChicago18Document doc hBounds.1.2 hBounds.2

theorem decodeChicago18DocumentVal_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : ["schemaVersion", "style", "records", "clusters"].contains bad = false) :
    ∃ k, decodeChicago18DocumentVal (.jobj kvs) = .error (.unknownField k) ∧
         ["schemaVersion", "style", "records", "clusters"].contains k = false := by
  unfold decodeChicago18DocumentVal
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(["schemaVersion", "style", "records", "clusters"].contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeChicago18Record_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : chicago18RecordAllowedKeys.contains bad = false) :
    ∃ k, decodeChicago18Record (.jobj kvs) = .error (.unknownField k) ∧
         chicago18RecordAllowedKeys.contains k = false := by
  unfold decodeChicago18Record
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(chicago18RecordAllowedKeys.contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeChicago18Section_rejects_forbidden_char (s : String) (c : Char)
    (hc : c ∈ s.toList) (hForbid : isForbiddenControl c = true) :
    decodeChicago18Section (.jstr s) = .error (.invalidCleanText "section") := by
  have hNotClean : isCleanChars s.toList = false := by
    unfold isCleanChars
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [hForbid]⟩
  simp only [decodeChicago18Section, reqClean, reqStr, bind_ok, CleanText.ofString?, CleanText.ofChars?,
    hNotClean, Bool.false_eq_true, ↓reduceDIte]
  rfl

theorem decodeChicago18Section_rejects_unknown (ct : CleanText)
    (hParse : Chicago18Section.parse ct.val = none)
    (hNotUnsup : isUnsupportedChicago18Code ct.chars = false) :
    decodeChicago18Section (.jstr ct.val) = .error (.invalidValue "section" ct.val) := by
  simp [decodeChicago18Section, reqClean_of_clean, bind_ok, hParse, hNotUnsup]

theorem decodeChicago18Section_rejects_all_ctr_sections (sec : CampCite.CTR13.CTRSection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
    | (rename_i s; cases s <;>
        first
        | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
        | rfl)
    | rfl

theorem decodeChicago18Section_rejects_all_apa_sections (sec : CampCite.APA7.APASection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.APA7.APASection.isUnsupported] at h; done)
    | rfl

theorem decodeChicago18Section_rejects_all_harvard_au_sections (sec : CampCite.HarvardAU.HarvardAUSection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.HarvardAU.HarvardAUSection.isUnsupported] at h; done)
    | rfl

theorem decodeChicago18Section_rejects_all_ieee_sections (sec : CampCite.IEEE.IEEESection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.IEEE.IEEESection.isUnsupported] at h; done)
    | rfl

theorem decodeChicago18Section_rejects_all_vancouver_sections (sec : CampCite.Vancouver.VancouverSection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.Vancouver.VancouverSection.isUnsupported] at h; done)
    | rfl

theorem decodeChicago18Section_rejects_all_mla9_sections (sec : CampCite.MLA9.MLASection)
    (h : sec.isUnsupported = false) :
    decodeChicago18Section (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.MLA9.MLASection.isUnsupported] at h; done)
    | rfl

theorem decodeStyleRequestJson_chicago18_roundtrip (b : JsonBounds) (doc : Chicago18Document)
    (hBounds : withinChicago18WireBounds b doc = true) :
    decodeStyleRequestJson b (encodeChicago18DocumentJson doc) = .ok (.chicago18 doc) := by
  simp only [withinChicago18WireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeChicago18DocumentJson
  rw [parseJson_printJson b (encodeChicago18Document doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeChicago18DocumentVal_encodeChicago18Document doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeChicago18Document doc) =
      StyleRequest.chicago18 <$> decodeChicago18DocumentVal (encodeChicago18Document doc) := by
    unfold decodeStyleRequestVal
    cases hSys : doc.system <;>
      simp [encodeChicago18Document, reqObj, objField?, hSys, ChicagoSystem.code, bind_ok]
  rw [bind_ok, hStep, hDoc]
  rfl

theorem decodeStyleRequestVal_routes_chicago18 (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "chicago_nb") ∨
         objField? kvs "style" = some (.jstr "chicago_ad")) :
    decodeStyleRequestVal (.jobj kvs) =
      StyleRequest.chicago18 <$> decodeChicago18DocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  rcases h with h | h <;> simp [reqObj, bind_ok, h]

end CampCite.Export.Proofs
