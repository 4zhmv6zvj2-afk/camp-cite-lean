import CampCite.MLA9.Plan
import CampCite.CTR13.Section
import CampCite.APA7.Section
import CampCite.HarvardAU.Section
import CampCite.IEEE.Section
import CampCite.Vancouver.Section
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireCodecMLA9
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.MLA9
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeMLASection_encodeMLASection (sec : MLASection)
    (hValid : validMLASection sec = true) :
    decodeMLASection (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validMLASection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [MLASection.code, decodeMLASection, reqClean_of_clean, bind_ok,
      hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

private theorem reqMLASectionField_of_some (kvs : List (String × JsonVal))
    (sec : MLASection) (h : objField? kvs "section" = some (.jstr sec.code))
    (hValid : validMLASection sec = true) :
    reqMLASectionField kvs "section" = .ok sec := by
  unfold reqMLASectionField
  rw [h]
  exact decodeMLASection_encodeMLASection sec hValid

private theorem optOptBoolFieldMLA_of_map (kvs : List (String × JsonVal)) (k : String)
    (bOpt : Option Bool) (h : objField? kvs k = bOpt.map .jbool) :
    optOptBoolFieldMLA kvs k = .ok bOpt := by
  unfold optOptBoolFieldMLA
  rw [h]
  cases bOpt <;> rfl

private theorem optOptWorkTitleFieldMLA_of_map (kvs : List (String × JsonVal)) (k : String)
    (wtOpt : Option WorkTitle) (hLim : optTitleWithinLimitMLA wtOpt = true)
    (h : objField? kvs k = wtOpt.map encodeWorkTitle) :
    optOptWorkTitleFieldMLA kvs k = .ok wtOpt := by
  unfold optOptWorkTitleFieldMLA
  rw [h]
  cases wtOpt with
  | none => rfl
  | some wt =>
    simp only [optTitleWithinLimitMLA, decide_eq_true_eq] at hLim
    simp only [Option.map_some, encodeWorkTitle]
    have hRt := decodeWorkTitle_encodeWorkTitle wt hLim
    simp only [encodeWorkTitle] at hRt
    rw [hRt]
    rfl

private theorem mlaContainerFields_lookup (c : MLAContainer) :
    let kvs := optFields (encodeMLAContainerFields c)
    checkAllowedKeys mlaContainerAllowedKeys kvs = .ok () ∧
    objField? kvs "title" = c.title.map (fun t => .jstr t.text.val) ∧
    objField? kvs "titlePreserveCase" = (if c.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "contributors" = (if c.contributors.isEmpty then none else some (.jarr (c.contributors.map encodeContributor))) ∧
    objField? kvs "version" = c.version.map (fun t => .jstr t.val) ∧
    objField? kvs "number" = c.number.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = c.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = c.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "publisher" = c.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "date" = some (encodeDateStatus c.date) ∧
    objField? kvs "location" = c.location.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = c.locator.map encodeLocator ∧
    objField? kvs "doi" = c.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = c.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "accessedDate" = c.accessedDate.map encodePartialDate := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields mlaContainerAllowedKeys (encodeMLAContainerFields c) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeMLAContainerFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeMLAContainer_encodeMLAContainer (c : MLAContainer)
    (hValid : validMLAContainerForWire c = true) :
    decodeMLAContainer (encodeMLAContainer c) = .ok c := by
  have hDoiValid : (match c.doi with | none => true | some u => u.isValidDoi) = true := hValid
  have ⟨hKeys, hTit, hTPres, hContrib, hVer, hNum, hVol, hIss, hPub, hDate, hLoc, hLctr, hDoi, hUrl, hAcc⟩ :=
    mlaContainerFields_lookup c
  have hTitVal : optCleanField (optFields (encodeMLAContainerFields c)) "title" =
      .ok (c.title.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hTit]; cases c.title <;> rfl
  unfold decodeMLAContainer encodeMLAContainer
  simp only [reqObj, bind_ok, hKeys, hTitVal,
    optBoolField_of_ite _ "titlePreserveCase" c.titlePreserveCase hTPres,
    optContributorsField_of_ite _ "contributors" c.contributors hContrib,
    optCleanField_of_map _ "version" c.version hVer,
    optCleanField_of_map _ "number" c.number hNum,
    optCleanField_of_map _ "volume" c.volume hVol,
    optCleanField_of_map _ "issue" c.issue hIss,
    optCleanField_of_map _ "publisher" c.publisher hPub,
    optDateStatusField_of_some _ c.date hDate,
    optCleanField_of_map _ "location" c.location hLoc,
    optLocatorField_of_map _ c.locator hLctr,
    optDoiField_of_map _ "doi" c.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" c.url hUrl,
    optPartialDateField_of_map _ "accessedDate" c.accessedDate hAcc]
  have hTitId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text c.title) = c.title := by
    cases c.title with
    | none => rfl
    | some ctObj => cases ctObj; rfl
  rw [hTitId]

private theorem optMLAContainerField_of_map (kvs : List (String × JsonVal)) (k : String)
    (cOpt : Option MLAContainer)
    (hValid : (match cOpt with | none => true | some c => validMLAContainerForWire c) = true)
    (h : objField? kvs k = cOpt.map encodeMLAContainer) :
    optMLAContainerField kvs k = .ok cOpt := by
  unfold optMLAContainerField
  rw [h]
  cases cOpt with
  | none => rfl
  | some c =>
    simp only [Option.map_some, encodeMLAContainer]
    have hRt := decodeMLAContainer_encodeMLAContainer c hValid
    simp only [encodeMLAContainer] at hRt
    rw [hRt]
    rfl

private theorem mlaRecordFields_lookup (r : MLARecord) :
    let kvs := optFields (encodeMLARecordFields r)
    checkAllowedKeys mlaRecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.mlaSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "otherContributors" = (if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "shortTitle" = r.shortTitle.map encodeWorkTitle ∧
    objField? kvs "isTitleDescription" = (if r.isTitleDescription then some (.jbool true) else none) ∧
    objField? kvs "isStandalone" = r.isStandalone.map .jbool ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "containerPreserveCase" = (if r.containerPreserveCase then some (.jbool true) else none) ∧
    objField? kvs "version" = r.version.map (fun t => .jstr t.val) ∧
    objField? kvs "number" = r.number.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = r.publisherPlace.map (fun t => .jstr t.val) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "originalDate" = r.originalDate.map encodePartialDate ∧
    objField? kvs "location" = r.location.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "genre" = r.genre.map (fun t => .jstr t.val) ∧
    objField? kvs "institution" = r.institution.map (fun t => .jstr t.val) ∧
    objField? kvs "handle" = r.handle.map (fun t => .jstr t.val) ∧
    objField? kvs "secondContainer" = r.secondContainer.map encodeMLAContainer ∧
    objField? kvs "inTextOnly" = (if r.inTextOnly then some (.jbool true) else none) ∧
    objField? kvs "secondaryOnly" = (if r.secondaryOnly then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields mlaRecordAllowedKeys (encodeMLARecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeMLARecordFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeMLARecord_encodeMLARecord (r : MLARecord)
    (hRec : validMLARecordForWire r = true) :
    decodeMLARecord (encodeMLARecord r) = .ok r := by
  simp only [validMLARecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validMLASection r.mlaSection = true := hRec.1.1.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.1.1.2
  have hShortLim : optTitleWithinLimitMLA r.shortTitle = true := hRec.1.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.1.2
  have hScValid : (match r.secondContainer with | none => true | some c => validMLAContainerForWire c) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hOc, hEtAl, hTitle, hTPres, hShort, hItd, hIsa,
        hCont, hCPres, hVer, hNum, hVol, hIss, hPub, hPlace, hDate, hOrigD, hLoc, hLctr,
        hDoi, hUrl, hAcc, hGenre, hInst, hHdl, hSc, hIto, hSo⟩ := mlaRecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeMLARecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hContVal : optCleanField (optFields (encodeMLARecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeMLARecord encodeMLARecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqMLASectionField_of_some _ r.mlaSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optContributorsField_of_ite _ "otherContributors" r.otherContributors hOc,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optOptWorkTitleFieldMLA_of_map _ "shortTitle" r.shortTitle hShortLim hShort,
    optBoolField_of_ite _ "isTitleDescription" r.isTitleDescription hItd,
    optOptBoolFieldMLA_of_map _ "isStandalone" r.isStandalone hIsa,
    hContVal,
    optBoolField_of_ite _ "containerPreserveCase" r.containerPreserveCase hCPres,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "number" r.number hNum,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    optCleanField_of_map _ "publisherPlace" r.publisherPlace hPlace,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "originalDate" r.originalDate hOrigD,
    optCleanField_of_map _ "location" r.location hLoc,
    optLocatorField_of_map _ r.locator hLctr,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optCleanField_of_map _ "genre" r.genre hGenre,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "handle" r.handle hHdl,
    optMLAContainerField_of_map _ "secondContainer" r.secondContainer hScValid hSc,
    optBoolField_of_ite _ "inTextOnly" r.inTextOnly hIto,
    optBoolField_of_ite _ "secondaryOnly" r.secondaryOnly hSo]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeMLADocumentVal_encodeMLADocument (doc : MLADocument)
    (hRecsValid : doc.records.all validMLARecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeMLADocumentVal (encodeMLADocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls⟩
  have hRecs : decodeList "records" decodeMLARecord
      (.jarr (recs.map encodeMLARecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeMLARecord_encodeMLARecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeMLADocument, decodeMLADocumentVal, reqObj, checkAllowedKeys, objField?,
    hRecs, hCls, hNotGt, bind_ok]

theorem decodeMLADocumentJson_encodeMLADocumentJson (b : JsonBounds)
    (doc : MLADocument) (hBounds : withinMLAWireBounds b doc = true) :
    decodeMLADocumentJson b (encodeMLADocumentJson doc) = .ok doc := by
  simp only [withinMLAWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeMLADocumentJson encodeMLADocumentJson
  rw [parseJson_printJson b (encodeMLADocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeMLADocumentVal_encodeMLADocument doc hBounds.1.2 hBounds.2

theorem decodeMLADocumentVal_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal) (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : ["schemaVersion", "style", "records", "clusters"].contains bad = false) :
    ∃ k, decodeMLADocumentVal (.jobj kvs) = .error (.unknownField k) ∧
         ["schemaVersion", "style", "records", "clusters"].contains k = false := by
  unfold decodeMLADocumentVal
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(["schemaVersion", "style", "records", "clusters"].contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeMLARecord_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal) (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : mlaRecordAllowedKeys.contains bad = false) :
    ∃ k, decodeMLARecord (.jobj kvs) = .error (.unknownField k) ∧
         mlaRecordAllowedKeys.contains k = false := by
  unfold decodeMLARecord
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(mlaRecordAllowedKeys.contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeMLAContainer_rejects_unknown_field (kvs : List (String × JsonVal))
    (bad : String) (v : JsonVal) (hMem : (bad, v) ∈ kvs)
    (hNotAllowed : mlaContainerAllowedKeys.contains bad = false) :
    ∃ k, decodeMLAContainer (.jobj kvs) = .error (.unknownField k) ∧
         mlaContainerAllowedKeys.contains k = false := by
  unfold decodeMLAContainer
  simp only [reqObj, bind_ok, checkAllowedKeys]
  cases hFind : kvs.find? (fun p => !(mlaContainerAllowedKeys.contains p.1)) with
  | none =>
    have hAll := List.find?_eq_none.mp hFind (bad, v) hMem
    exact absurd (by dsimp only; rw [hNotAllowed]; rfl) hAll
  | some kv =>
    have hPred := List.find?_some hFind
    simp only [Bool.not_eq_true'] at hPred
    exact ⟨kv.1, rfl, hPred⟩

theorem decodeMLASection_rejects_forbidden_char (s : String) (c : Char)
    (hc : c ∈ s.toList) (hForbid : isForbiddenControl c = true) :
    decodeMLASection (.jstr s) = .error (.invalidCleanText "section") := by
  have hNotClean : isCleanChars s.toList = false := by
    unfold isCleanChars
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [hForbid]⟩
  simp only [decodeMLASection, reqClean, reqStr, bind_ok, CleanText.ofString?, CleanText.ofChars?,
    hNotClean, Bool.false_eq_true, ↓reduceDIte]
  rfl

theorem decodeMLASection_rejects_unknown (ct : CleanText)
    (hParse : MLASection.parse ct.val = none)
    (hNotUnsup : isUnsupportedMLACode ct.chars = false) :
    decodeMLASection (.jstr ct.val) = .error (.invalidValue "section" ct.val) := by
  simp [decodeMLASection, reqClean_of_clean, bind_ok, hParse, hNotUnsup]

theorem decodeMLASection_rejects_all_ctr_sections (sec : CampCite.CTR13.CTRSection)
    (h : sec.isUnsupported = false) :
    decodeMLASection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
    | (rename_i s; cases s <;>
        first
        | (simp [CampCite.CTR13.CTRSection.isUnsupported] at h; done)
        | rfl)
    | rfl

theorem decodeMLASection_rejects_all_apa_sections (sec : CampCite.APA7.APASection)
    (h : sec.isUnsupported = false) :
    decodeMLASection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.APA7.APASection.isUnsupported] at h; done)
    | rfl

theorem decodeMLASection_rejects_all_harvard_au_sections (sec : CampCite.HarvardAU.HarvardAUSection)
    (h : sec.isUnsupported = false) :
    decodeMLASection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.HarvardAU.HarvardAUSection.isUnsupported] at h; done)
    | rfl

theorem decodeMLASection_rejects_all_ieee_sections (sec : CampCite.IEEE.IEEESection)
    (h : sec.isUnsupported = false) :
    decodeMLASection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.IEEE.IEEESection.isUnsupported] at h; done)
    | rfl

theorem decodeMLASection_rejects_all_vancouver_sections (sec : CampCite.Vancouver.VancouverSection)
    (h : sec.isUnsupported = false) :
    decodeMLASection (.jstr sec.code) = .error (.invalidValue "section" sec.code) := by
  cases sec <;>
    first
    | (simp [CampCite.Vancouver.VancouverSection.isUnsupported] at h; done)
    | rfl

theorem decodeStyleRequestVal_routes_mla9 (kvs : List (String × JsonVal))
    (h : objField? kvs "style" = some (.jstr "mla9")) :
    decodeStyleRequestVal (.jobj kvs) = StyleRequest.mla9 <$> decodeMLADocumentVal (.jobj kvs) := by
  unfold decodeStyleRequestVal
  simp [reqObj, bind_ok, h]

theorem decodeStyleRequestJson_mla9_roundtrip (b : JsonBounds) (doc : MLADocument)
    (hBounds : withinMLAWireBounds b doc = true) :
    decodeStyleRequestJson b (encodeMLADocumentJson doc) = .ok (.mla9 doc) := by
  simp only [withinMLAWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeMLADocumentJson
  rw [parseJson_printJson b (encodeMLADocument doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeMLADocumentVal_encodeMLADocument doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeMLADocument doc) =
      StyleRequest.mla9 <$> decodeMLADocumentVal (encodeMLADocument doc) := by
    unfold decodeStyleRequestVal
    simp only [encodeMLADocument, reqObj, objField?, bind_ok]
    rfl
  rw [bind_ok, hStep, hDoc]
  rfl

end CampCite.Export.Proofs
