import CampCite.IEEE.Plan
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.IEEE
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeIEEESection_encodeIEEESection (sec : IEEESection)
    (hValid : validIEEESection sec = true) :
    decodeIEEESection (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validIEEESection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [IEEESection.code, decodeIEEESection, reqClean_of_clean, bind_ok,
      hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

theorem decodeIEEEPubStatus_encodeIEEEPubStatus (ps : IEEEPubStatus) :
    decodeIEEEPubStatus (encodeIEEEPubStatus ps) = .ok ps := by
  cases ps <;> rfl

private theorem reqIEEESectionField_of_some (kvs : List (String × JsonVal))
    (sec : IEEESection) (h : objField? kvs "section" = some (.jstr sec.code))
    (hValid : validIEEESection sec = true) :
    reqIEEESectionField kvs "section" = .ok sec := by
  unfold reqIEEESectionField
  rw [h]
  exact decodeIEEESection_encodeIEEESection sec hValid

private theorem optPubStatusField_of_map (kvs : List (String × JsonVal)) (k : String)
    (psOpt : Option IEEEPubStatus) (h : objField? kvs k = psOpt.map encodeIEEEPubStatus) :
    optPubStatusField kvs k = .ok psOpt := by
  unfold optPubStatusField
  rw [h]
  cases psOpt with
  | none => rfl
  | some ps => cases ps <;> rfl

private theorem optOptWorkTitleFieldIEEE_of_map (kvs : List (String × JsonVal)) (k : String)
    (wtOpt : Option WorkTitle) (hLim : optTitleWithinLimitIEEE wtOpt = true)
    (h : objField? kvs k = wtOpt.map encodeWorkTitle) :
    optOptWorkTitleFieldIEEE kvs k = .ok wtOpt := by
  unfold optOptWorkTitleFieldIEEE
  rw [h]
  cases wtOpt with
  | none => rfl
  | some wt =>
    simp only [optTitleWithinLimitIEEE, decide_eq_true_eq] at hLim
    simp only [Option.map_some, encodeWorkTitle]
    have hRt := decodeWorkTitle_encodeWorkTitle wt hLim
    simp only [encodeWorkTitle] at hRt
    rw [hRt]
    rfl

private theorem ieeeRecordFields_lookup (r : IEEERecord) :
    let kvs := optFields (encodeIEEERecordFields r)
    checkAllowedKeys ieeeRecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.ieeeSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "conferenceDate" = r.conferenceDate.map encodePartialDate ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "pubStatus" = r.pubStatus.map encodeIEEEPubStatus ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "shortTitle" = r.shortTitle.map encodeWorkTitle ∧
    objField? kvs "translatedTitle" = r.translatedTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "originalLanguage" = r.originalLanguage.map (fun t => .jstr t.val) ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "series" = r.series.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "partLabel" = r.partLabel.map (fun t => .jstr t.val) ∧
    objField? kvs "chapterNumber" = r.chapterNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "sectionNumber" = r.sectionNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "articleNumber" = r.articleNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = r.publisherPlace.map (fun t => .jstr t.val) ∧
    objField? kvs "institution" = r.institution.map (fun t => .jstr t.val) ∧
    objField? kvs "department" = r.department.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceName" = r.conferenceName.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceLocation" = r.conferenceLocation.map (fun t => .jstr t.val) ∧
    objField? kvs "reportNumber" = r.reportNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "paperNumber" = r.paperNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "patentNumber" = r.patentNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "standardNumber" = r.standardNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "version" = r.version.map (fun t => .jstr t.val) ∧
    objField? kvs "repository" = r.repository.map (fun t => .jstr t.val) ∧
    objField? kvs "medium" = r.medium.map (fun t => .jstr t.val) ∧
    objField? kvs "genre" = r.genre.map (fun t => .jstr t.val) ∧
    objField? kvs "courseCode" = r.courseCode.map (fun t => .jstr t.val) ∧
    objField? kvs "semester" = r.semester.map (fun t => .jstr t.val) ∧
    objField? kvs "arxivId" = r.arxivId.map (fun t => .jstr t.val) ∧
    objField? kvs "legalCitation" = r.legalCitation.map (fun t => .jstr t.val) ∧
    objField? kvs "court" = r.court.map (fun t => .jstr t.val) ∧
    objField? kvs "jurisdiction" = r.jurisdiction.map (fun t => .jstr t.val) ∧
    objField? kvs "note" = r.note.map (fun t => .jstr t.val) ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "useDoiUrl" = (if r.useDoiUrl then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields ieeeRecordAllowedKeys (encodeIEEERecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals
    (unfold encodeIEEERecordFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeIEEERecord_encodeIEEERecord (r : IEEERecord)
    (hRec : validIEEERecordForWire r = true) :
    decodeIEEERecord (encodeIEEERecord r) = .ok r := by
  simp only [validIEEERecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validIEEESection r.ieeeSection = true := hRec.1.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.1.2
  have hShortLim : optTitleWithinLimitIEEE r.shortTitle = true := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hEtAl, hDate, hCDate, hAcc, hPubS, hTitle, hTPres,
        hShort, hTrans, hOrigLang, hCont, hEdn, hSer, hVol, hIss, hPart, hChap, hSect, hArt,
        hLoc, hPub, hPlace, hInst, hDept, hConfN, hConfL, hRep, hPaper, hPat, hStd, hVer,
        hRepo, hMed, hGenre, hCourse, hSem, hArxiv, hLeg, hCourt, hJur, hNote, hDoi, hUrl,
        hUseDoi⟩ := ieeeRecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeIEEERecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hContVal : optCleanField (optFields (encodeIEEERecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeIEEERecord encodeIEEERecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqIEEESectionField_of_some _ r.ieeeSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "conferenceDate" r.conferenceDate hCDate,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optPubStatusField_of_map _ "pubStatus" r.pubStatus hPubS,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optOptWorkTitleFieldIEEE_of_map _ "shortTitle" r.shortTitle hShortLim hShort,
    optCleanField_of_map _ "translatedTitle" r.translatedTitle hTrans,
    optCleanField_of_map _ "originalLanguage" r.originalLanguage hOrigLang,
    hContVal,
    optCleanField_of_map _ "edition" r.edition hEdn,
    optCleanField_of_map _ "series" r.series hSer,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "partLabel" r.partLabel hPart,
    optCleanField_of_map _ "chapterNumber" r.chapterNumber hChap,
    optCleanField_of_map _ "sectionNumber" r.sectionNumber hSect,
    optCleanField_of_map _ "articleNumber" r.articleNumber hArt,
    optLocatorField_of_map _ r.locator hLoc,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    optCleanField_of_map _ "publisherPlace" r.publisherPlace hPlace,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "department" r.department hDept,
    optCleanField_of_map _ "conferenceName" r.conferenceName hConfN,
    optCleanField_of_map _ "conferenceLocation" r.conferenceLocation hConfL,
    optCleanField_of_map _ "reportNumber" r.reportNumber hRep,
    optCleanField_of_map _ "paperNumber" r.paperNumber hPaper,
    optCleanField_of_map _ "patentNumber" r.patentNumber hPat,
    optCleanField_of_map _ "standardNumber" r.standardNumber hStd,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "repository" r.repository hRepo,
    optCleanField_of_map _ "medium" r.medium hMed,
    optCleanField_of_map _ "genre" r.genre hGenre,
    optCleanField_of_map _ "courseCode" r.courseCode hCourse,
    optCleanField_of_map _ "semester" r.semester hSem,
    optCleanField_of_map _ "arxivId" r.arxivId hArxiv,
    optCleanField_of_map _ "legalCitation" r.legalCitation hLeg,
    optCleanField_of_map _ "court" r.court hCourt,
    optCleanField_of_map _ "jurisdiction" r.jurisdiction hJur,
    optCleanField_of_map _ "note" r.note hNote,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optBoolField_of_ite _ "useDoiUrl" r.useDoiUrl hUseDoi]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeIEEEDocumentVal_encodeIEEEDocument (doc : IEEEDocument)
    (hRecsValid : doc.records.all validIEEERecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeIEEEDocumentVal (encodeIEEEDocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls⟩
  have hRecs : decodeList "records" decodeIEEERecord
      (.jarr (recs.map encodeIEEERecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeIEEERecord_encodeIEEERecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeIEEEDocument, decodeIEEEDocumentVal, reqObj, checkAllowedKeys, objField?,
    hRecs, hCls, hNotGt, bind_ok]

theorem decodeIEEEDocumentJson_encodeIEEEDocumentJson (b : JsonBounds)
    (doc : IEEEDocument) (hBounds : withinIEEEWireBounds b doc = true) :
    decodeIEEEDocumentJson b (encodeIEEEDocumentJson doc) = .ok doc := by
  simp only [withinIEEEWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeIEEEDocumentJson encodeIEEEDocumentJson
  rw [parseJson_printJson b (encodeIEEEDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeIEEEDocumentVal_encodeIEEEDocument doc hBounds.1.2 hBounds.2

theorem decodeStyleRequestJson_ieee_roundtrip (b : JsonBounds) (doc : IEEEDocument)
    (hBounds : withinIEEEWireBounds b doc = true) :
    decodeStyleRequestJson b (encodeIEEEDocumentJson doc) = .ok (.ieee doc) := by
  simp only [withinIEEEWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeIEEEDocumentJson
  rw [parseJson_printJson b (encodeIEEEDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeIEEEDocumentVal_encodeIEEEDocument doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeIEEEDocument doc) =
      StyleRequest.ieee <$> decodeIEEEDocumentVal (encodeIEEEDocument doc) := by
    unfold decodeStyleRequestVal
    simp only [encodeIEEEDocument, reqObj, objField?, bind_ok]
    rfl
  rw [bind_ok, hStep, hDoc]
  rfl

theorem decodeStyleRequestVal_routes_ctr13_default (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = none ∨ objField? kvs "style" = some .jnull ∨
         objField? kvs "style" = some (.jstr "harvard_ctr")) :
    decodeStyleRequestVal (.jobj kvs) = StyleRequest.ctr13 <$> decodeDocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  rcases h with h | h | h <;> simp [reqObj, bind_ok, h]

theorem decodeStyleRequestVal_routes_apa7 (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "apa7")) :
    decodeStyleRequestVal (.jobj kvs) = StyleRequest.apa7 <$> decodeAPADocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  simp [reqObj, bind_ok, h]

theorem decodeStyleRequestVal_routes_harvardAU (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "harvard_au")) :
    decodeStyleRequestVal (.jobj kvs) =
      StyleRequest.harvardAU <$> decodeHarvardAUDocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  simp [reqObj, bind_ok, h]

theorem decodeStyleRequestVal_routes_ieee (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "ieee")) :
    decodeStyleRequestVal (.jobj kvs) = StyleRequest.ieee <$> decodeIEEEDocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  simp [reqObj, bind_ok, h]

theorem decodeIEEEDocumentVal_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : ["schemaVersion", "style", "records", "clusters"].contains bad = false) :
    ∃ k, decodeIEEEDocumentVal (.jobj kvs) = .error (.unknownField k) ∧
         ["schemaVersion", "style", "records", "clusters"].contains k = false := by
  unfold decodeIEEEDocumentVal
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(["schemaVersion", "style", "records", "clusters"].contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeIEEERecord_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : ieeeRecordAllowedKeys.contains bad = false) :
    ∃ k, decodeIEEERecord (.jobj kvs) = .error (.unknownField k) ∧
         ieeeRecordAllowedKeys.contains k = false := by
  unfold decodeIEEERecord
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(ieeeRecordAllowedKeys.contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeIEEESection_rejects_forbidden_char (s : String) (c : Char)
    (hc : c ∈ s.toList) (hForbid : isForbiddenControl c = true) :
    decodeIEEESection (.jstr s) = .error (.invalidCleanText "section") := by
  have hNotClean : isCleanChars s.toList = false := by
    unfold isCleanChars
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [hForbid]⟩
  simp only [decodeIEEESection, reqClean, reqStr, bind_ok, CleanText.ofString?, CleanText.ofChars?,
    hNotClean, Bool.false_eq_true, ↓reduceDIte]
  rfl

theorem decodeIEEESection_rejects_unknown (ct : CleanText)
    (hParse : IEEESection.parse ct.val = none)
    (hNotUnsup : isUnsupportedIEEECode ct.chars = false) :
    decodeIEEESection (.jstr ct.val) = .error (.invalidValue "section" ct.val) := by
  simp [decodeIEEESection, reqClean_of_clean, bind_ok, hParse, hNotUnsup]

theorem decodeIEEESection_rejects_all_ctr_sections (sec : CampCite.CTR13.CTRSection)
    (h : sec.isUnsupported = false) :
    decodeIEEESection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
    | (rename_i s; cases s <;>
        first
        | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
        | rfl)
    | rfl

theorem decodeIEEESection_rejects_all_apa_sections (sec : CampCite.APA7.APASection)
    (h : sec.isUnsupported = false) :
    decodeIEEESection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.APA7.APASection.isUnsupported] at h; done)
    | rfl

theorem decodeIEEESection_rejects_all_harvard_au_sections (sec : CampCite.HarvardAU.HarvardAUSection)
    (h : sec.isUnsupported = false) :
    decodeIEEESection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.HarvardAU.HarvardAUSection.isUnsupported] at h; done)
    | rfl

end CampCite.Export.Proofs
