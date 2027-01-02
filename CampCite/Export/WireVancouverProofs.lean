import CampCite.Vancouver.Plan
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.Vancouver
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeVancouverSection_encodeVancouverSection (sec : VancouverSection)
    (hValid : validVancouverSection sec = true) :
    decodeVancouverSection (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validVancouverSection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [VancouverSection.code, decodeVancouverSection, reqClean_of_clean, bind_ok,
      hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

private theorem reqVancouverSectionField_of_some (kvs : List (String × JsonVal))
    (sec : VancouverSection) (h : objField? kvs "section" = some (.jstr sec.code))
    (hValid : validVancouverSection sec = true) :
    reqVancouverSectionField kvs "section" = .ok sec := by
  unfold reqVancouverSectionField
  rw [h]
  exact decodeVancouverSection_encodeVancouverSection sec hValid

private theorem vancouverRecordFields_lookup (r : VancouverRecord) :
    let kvs := optFields (encodeVancouverRecordFields r)
    checkAllowedKeys vancouverRecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.vancouverSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "updatedDate" = r.updatedDate.map encodePartialDate ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "eventDate" = r.eventDate.map encodePartialDate ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "translatedTitle" = r.translatedTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "originalLanguage" = r.originalLanguage.map (fun t => .jstr t.val) ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "series" = r.series.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "partLabel" = r.partLabel.map (fun t => .jstr t.val) ∧
    objField? kvs "supplement" = r.supplement.map (fun t => .jstr t.val) ∧
    objField? kvs "articleNumber" = r.articleNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = r.publisherPlace.map (fun t => .jstr t.val) ∧
    objField? kvs "institution" = r.institution.map (fun t => .jstr t.val) ∧
    objField? kvs "eventName" = r.eventName.map (fun t => .jstr t.val) ∧
    objField? kvs "eventLocation" = r.eventLocation.map (fun t => .jstr t.val) ∧
    objField? kvs "reportNumber" = r.reportNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "patentNumber" = r.patentNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "patentCountry" = r.patentCountry.map (fun t => .jstr t.val) ∧
    objField? kvs "degreeType" = r.degreeType.map (fun t => .jstr t.val) ∧
    objField? kvs "medium" = r.medium.map (fun t => .jstr t.val) ∧
    objField? kvs "version" = r.version.map (fun t => .jstr t.val) ∧
    objField? kvs "repository" = r.repository.map (fun t => .jstr t.val) ∧
    objField? kvs "legalCitation" = r.legalCitation.map (fun t => .jstr t.val) ∧
    objField? kvs "sectionColumn" = r.sectionColumn.map (fun t => .jstr t.val) ∧
    objField? kvs "scale" = r.scale.map (fun t => .jstr t.val) ∧
    objField? kvs "extent" = r.extent.map (fun t => .jstr t.val) ∧
    objField? kvs "pmid" = r.pmid.map (fun t => .jstr t.val) ∧
    objField? kvs "pmcid" = r.pmcid.map (fun t => .jstr t.val) ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "note" = r.note.map (fun t => .jstr t.val) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields vancouverRecordAllowedKeys (encodeVancouverRecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeVancouverRecordFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeVancouverRecord_encodeVancouverRecord (r : VancouverRecord)
    (hRec : validVancouverRecordForWire r = true) :
    decodeVancouverRecord (encodeVancouverRecord r) = .ok r := by
  simp only [validVancouverRecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validVancouverSection r.vancouverSection = true := hRec.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hEtAl, hDate, hUpd, hAcc, hEvD, hTitle, hTPres,
        hTrans, hOrigLang, hCont, hEdn, hSer, hVol, hIss, hPart, hSup, hArt, hLoc, hPub,
        hPlace, hInst, hEvN, hEvL, hRep, hPat, hPatC, hDeg, hMed, hVer, hRepo, hLeg, hSecCol,
        hScale, hExt, hPmid, hPmcid, hDoi, hUrl, hNote⟩ := vancouverRecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeVancouverRecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hContVal : optCleanField (optFields (encodeVancouverRecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeVancouverRecord encodeVancouverRecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqVancouverSectionField_of_some _ r.vancouverSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "updatedDate" r.updatedDate hUpd,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optPartialDateField_of_map _ "eventDate" r.eventDate hEvD,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optCleanField_of_map _ "translatedTitle" r.translatedTitle hTrans,
    optCleanField_of_map _ "originalLanguage" r.originalLanguage hOrigLang,
    hContVal,
    optCleanField_of_map _ "edition" r.edition hEdn,
    optCleanField_of_map _ "series" r.series hSer,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "partLabel" r.partLabel hPart,
    optCleanField_of_map _ "supplement" r.supplement hSup,
    optCleanField_of_map _ "articleNumber" r.articleNumber hArt,
    optLocatorField_of_map _ r.locator hLoc,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    optCleanField_of_map _ "publisherPlace" r.publisherPlace hPlace,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "eventName" r.eventName hEvN,
    optCleanField_of_map _ "eventLocation" r.eventLocation hEvL,
    optCleanField_of_map _ "reportNumber" r.reportNumber hRep,
    optCleanField_of_map _ "patentNumber" r.patentNumber hPat,
    optCleanField_of_map _ "patentCountry" r.patentCountry hPatC,
    optCleanField_of_map _ "degreeType" r.degreeType hDeg,
    optCleanField_of_map _ "medium" r.medium hMed,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "repository" r.repository hRepo,
    optCleanField_of_map _ "legalCitation" r.legalCitation hLeg,
    optCleanField_of_map _ "sectionColumn" r.sectionColumn hSecCol,
    optCleanField_of_map _ "scale" r.scale hScale,
    optCleanField_of_map _ "extent" r.extent hExt,
    optCleanField_of_map _ "pmid" r.pmid hPmid,
    optCleanField_of_map _ "pmcid" r.pmcid hPmcid,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optCleanField_of_map _ "note" r.note hNote]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeVancouverDocumentVal_encodeVancouverDocument (doc : VancouverDocument)
    (hRecsValid : doc.records.all validVancouverRecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeVancouverDocumentVal (encodeVancouverDocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls⟩
  have hRecs : decodeList "records" decodeVancouverRecord
      (.jarr (recs.map encodeVancouverRecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeVancouverRecord_encodeVancouverRecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeVancouverDocument, decodeVancouverDocumentVal, reqObj, checkAllowedKeys, objField?,
    hRecs, hCls, hNotGt, bind_ok]

theorem decodeVancouverDocumentJson_encodeVancouverDocumentJson (b : JsonBounds)
    (doc : VancouverDocument) (hBounds : withinVancouverWireBounds b doc = true) :
    decodeVancouverDocumentJson b (encodeVancouverDocumentJson doc) = .ok doc := by
  simp only [withinVancouverWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeVancouverDocumentJson encodeVancouverDocumentJson
  rw [parseJson_printJson b (encodeVancouverDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeVancouverDocumentVal_encodeVancouverDocument doc hBounds.1.2 hBounds.2

theorem decodeStyleRequestJson_vancouver_roundtrip (b : JsonBounds) (doc : VancouverDocument)
    (hBounds : withinVancouverWireBounds b doc = true) :
    decodeStyleRequestJson b (encodeVancouverDocumentJson doc) = .ok (.vancouver doc) := by
  simp only [withinVancouverWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeVancouverDocumentJson
  rw [parseJson_printJson b (encodeVancouverDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeVancouverDocumentVal_encodeVancouverDocument doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeVancouverDocument doc) =
      StyleRequest.vancouver <$> decodeVancouverDocumentVal (encodeVancouverDocument doc) := by
    unfold decodeStyleRequestVal
    simp only [encodeVancouverDocument, reqObj, objField?, bind_ok]
    rfl
  rw [bind_ok, hStep, hDoc]
  rfl

theorem decodeStyleRequestVal_routes_vancouver (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "vancouver")) :
    decodeStyleRequestVal (.jobj kvs) =
      StyleRequest.vancouver <$> decodeVancouverDocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  simp [reqObj, bind_ok, h]

theorem decodeVancouverDocumentVal_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : ["schemaVersion", "style", "records", "clusters"].contains bad = false) :
    ∃ k, decodeVancouverDocumentVal (.jobj kvs) = .error (.unknownField k) ∧
         ["schemaVersion", "style", "records", "clusters"].contains k = false := by
  unfold decodeVancouverDocumentVal
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(["schemaVersion", "style", "records", "clusters"].contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeVancouverRecord_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal)
    (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : vancouverRecordAllowedKeys.contains bad = false) :
    ∃ k, decodeVancouverRecord (.jobj kvs) = .error (.unknownField k) ∧
         vancouverRecordAllowedKeys.contains k = false := by
  unfold decodeVancouverRecord
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(vancouverRecordAllowedKeys.contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeVancouverSection_rejects_forbidden_char (s : String) (c : Char)
    (hc : c ∈ s.toList) (hForbid : isForbiddenControl c = true) :
    decodeVancouverSection (.jstr s) = .error (.invalidCleanText "section") := by
  have hNotClean : isCleanChars s.toList = false := by
    unfold isCleanChars
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [hForbid]⟩
  simp only [decodeVancouverSection, reqClean, reqStr, bind_ok, CleanText.ofString?, CleanText.ofChars?,
    hNotClean, Bool.false_eq_true, ↓reduceDIte]
  rfl

theorem decodeVancouverSection_rejects_unknown (ct : CleanText)
    (hParse : VancouverSection.parse ct.val = none)
    (hNotUnsup : isUnsupportedVancouverCode ct.chars = false) :
    decodeVancouverSection (.jstr ct.val) = .error (.invalidValue "section" ct.val) := by
  simp [decodeVancouverSection, reqClean_of_clean, bind_ok, hParse, hNotUnsup]

theorem decodeVancouverSection_rejects_all_ctr_sections (sec : CampCite.CTR13.CTRSection)
    (h : sec.isUnsupported = false) :
    decodeVancouverSection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
    | (rename_i s; cases s <;>
        first
        | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
        | rfl)
    | rfl

theorem decodeVancouverSection_rejects_all_apa_sections (sec : CampCite.APA7.APASection)
    (h : sec.isUnsupported = false) :
    decodeVancouverSection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.APA7.APASection.isUnsupported] at h; done)
    | rfl

theorem decodeVancouverSection_rejects_all_harvard_au_sections (sec : CampCite.HarvardAU.HarvardAUSection)
    (h : sec.isUnsupported = false) :
    decodeVancouverSection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.HarvardAU.HarvardAUSection.isUnsupported] at h; done)
    | rfl

theorem decodeVancouverSection_rejects_all_ieee_sections (sec : CampCite.IEEE.IEEESection)
    (h : sec.isUnsupported = false) :
    decodeVancouverSection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.IEEE.IEEESection.isUnsupported] at h; done)
    | rfl

end CampCite.Export.Proofs
