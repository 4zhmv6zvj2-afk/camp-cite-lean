import CampCite.APA7.Plan
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.APA7
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeAPASection_encodeAPASection (sec : APASection) (hValid : validAPASection sec = true) :
    decodeAPASection (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validAPASection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [APASection.code, decodeAPASection, reqClean_of_clean, bind_ok, hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

private theorem optCleanListField_of_ite (kvs : List (String × JsonVal)) (k : String)
    (xs : List CleanText)
    (h : objField? kvs k = if xs.isEmpty then none else some (.jarr (xs.map (fun t => JsonVal.jstr t.val)))) :
    optCleanListField kvs k = .ok xs := by
  unfold optCleanListField
  rw [h]
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact decodeList_map_ok k (fun t => JsonVal.jstr t.val) (reqClean k) (reqClean_of_clean k) (x :: rest)

private theorem reqAPASectionField_of_some (kvs : List (String × JsonVal)) (sec : APASection)
    (h : objField? kvs "section" = some (.jstr sec.code)) (hValid : validAPASection sec = true) :
    reqAPASectionField kvs "section" = .ok sec := by
  unfold reqAPASectionField
  rw [h]
  exact decodeAPASection_encodeAPASection sec hValid

private theorem optOptWorkTitleField_of_map (kvs : List (String × JsonVal)) (k : String)
    (wtOpt : Option WorkTitle) (hLim : optTitleWithinLimit wtOpt = true)
    (h : objField? kvs k = wtOpt.map encodeWorkTitle) :
    optOptWorkTitleField kvs k = .ok wtOpt := by
  unfold optOptWorkTitleField
  rw [h]
  cases wtOpt with
  | none => rfl
  | some wt =>
    simp only [optTitleWithinLimit, decide_eq_true_eq] at hLim
    simp only [Option.map_some, encodeWorkTitle]
    have hRt := decodeWorkTitle_encodeWorkTitle wt hLim
    simp only [encodeWorkTitle] at hRt
    rw [hRt]
    rfl

private theorem apaRecordFields_lookup (r : APARecord) :
    let kvs := optFields (encodeAPARecordFields r)
    checkAllowedKeys apaRecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.apaSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "otherContributors" = (if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "originalDate" = r.originalDate.map encodePartialDate ∧
    objField? kvs "originalTitle" = r.originalTitle.map encodeWorkTitle ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "shortTitle" = r.shortTitle.map encodeWorkTitle ∧
    objField? kvs "translatedTitle" = r.translatedTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "containerPreserveCase" = (if r.containerPreserveCase then some (.jbool true) else none) ∧
    objField? kvs "volumeTitle" = r.volumeTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "volumeTitlePreserveCase" = (if r.volumeTitlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "collectionTitle" = r.collectionTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "supplement" = r.supplement.map (fun t => .jstr t.val) ∧
    objField? kvs "articleNumber" = r.articleNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = none ∧
    objField? kvs "institution" = r.institution.map (fun t => .jstr t.val) ∧
    objField? kvs "archive" = r.archive.map (fun t => .jstr t.val) ∧
    objField? kvs "archiveId" = r.archiveId.map (fun t => .jstr t.val) ∧
    objField? kvs "reportNumber" = r.reportNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "version" = r.version.map (fun t => .jstr t.val) ∧
    objField? kvs "genre" = r.genre.map (fun t => .jstr t.val) ∧
    objField? kvs "descriptors" = (if r.descriptors.isEmpty then none else some (.jarr (r.descriptors.map (fun t => .jstr t.val)))) ∧
    objField? kvs "handle" = r.handle.map (fun t => .jstr t.val) ∧
    objField? kvs "partLabel" = r.partLabel.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceName" = r.conferenceName.map (fun t => .jstr t.val) ∧
    objField? kvs "conferenceLocation" = r.conferenceLocation.map (fun t => .jstr t.val) ∧
    objField? kvs "jurisdiction" = r.jurisdiction.map (fun t => .jstr t.val) ∧
    objField? kvs "legalCitation" = r.legalCitation.map (fun t => .jstr t.val) ∧
    objField? kvs "court" = r.court.map (fun t => .jstr t.val) ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "arxivId" = r.arxivId.map (fun t => .jstr t.val) ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "isDynamicWeb" = (if r.isDynamicWeb then some (.jbool true) else none) ∧
    objField? kvs "isOngoing" = (if r.isOngoing then some (.jbool true) else none) ∧
    objField? kvs "inTextOnly" = (if r.inTextOnly then some (.jbool true) else none) ∧
    objField? kvs "secondaryOnly" = (if r.secondaryOnly then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields apaRecordAllowedKeys (encodeAPARecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact objField?_optFields_not_mem _ (encodeAPARecordFields r) rfl
    | (unfold encodeAPARecordFields
       repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
       exact objField?_optFields_eq _ _ _ rfl)

theorem decodeAPARecord_encodeAPARecord (r : APARecord) (hRec : validAPARecordForWire r = true) :
    decodeAPARecord (encodeAPARecord r) = .ok r := by
  simp only [validAPARecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validAPASection r.apaSection = true := hRec.1.1.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.1.1.2
  have hOrigLim : optTitleWithinLimit r.originalTitle = true := hRec.1.1.2
  have hShortLim : optTitleWithinLimit r.shortTitle = true := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hOth, hEtAl, hDate, hODate, hOTitle, hTitle, hTPres,
        hShort, hTrans, hCont, hCPres, hVTitle, hVPres, hColl, hEdn, hVol, hIss, hSupp, hArt,
        hLoc, hPub, hPlace, hInst, hArch, hArchId, hRep, hVer, hGenre, hDesc, hHandle, hPart,
        hConfN, hConfL, hJur, hLeg, hCourt, hDoi, hUrl, hArxiv, hAcc, hDyn, hOng, hInText, hSecOnly⟩ :=
    apaRecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeAPARecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hPlaceDec : optCleanField (optFields (encodeAPARecordFields r)) "publisherPlace" = .ok none := by
    simp [optCleanField, hPlace]
  have hContVal : optCleanField (optFields (encodeAPARecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeAPARecord decodeWireAPARecord encodeAPARecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqAPASectionField_of_some _ r.apaSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optContributorsField_of_ite _ "otherContributors" r.otherContributors hOth,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "originalDate" r.originalDate hODate,
    optOptWorkTitleField_of_map _ "originalTitle" r.originalTitle hOrigLim hOTitle,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optOptWorkTitleField_of_map _ "shortTitle" r.shortTitle hShortLim hShort,
    optCleanField_of_map _ "translatedTitle" r.translatedTitle hTrans,
    hContVal,
    optBoolField_of_ite _ "containerPreserveCase" r.containerPreserveCase hCPres,
    optCleanField_of_map _ "volumeTitle" r.volumeTitle hVTitle,
    optBoolField_of_ite _ "volumeTitlePreserveCase" r.volumeTitlePreserveCase hVPres,
    optCleanField_of_map _ "collectionTitle" r.collectionTitle hColl,
    optCleanField_of_map _ "edition" r.edition hEdn,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "supplement" r.supplement hSupp,
    optCleanField_of_map _ "articleNumber" r.articleNumber hArt,
    optLocatorField_of_map _ r.locator hLoc,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    hPlaceDec,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "archive" r.archive hArch,
    optCleanField_of_map _ "archiveId" r.archiveId hArchId,
    optCleanField_of_map _ "reportNumber" r.reportNumber hRep,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "genre" r.genre hGenre,
    optCleanListField_of_ite _ "descriptors" r.descriptors hDesc,
    optCleanField_of_map _ "handle" r.handle hHandle,
    optCleanField_of_map _ "partLabel" r.partLabel hPart,
    optCleanField_of_map _ "conferenceName" r.conferenceName hConfN,
    optCleanField_of_map _ "conferenceLocation" r.conferenceLocation hConfL,
    optCleanField_of_map _ "jurisdiction" r.jurisdiction hJur,
    optCleanField_of_map _ "legalCitation" r.legalCitation hLeg,
    optCleanField_of_map _ "court" r.court hCourt,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optCleanField_of_map _ "arxivId" r.arxivId hArxiv,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optBoolField_of_ite _ "isDynamicWeb" r.isDynamicWeb hDyn,
    optBoolField_of_ite _ "isOngoing" r.isOngoing hOng,
    optBoolField_of_ite _ "inTextOnly" r.inTextOnly hInText,
    optBoolField_of_ite _ "secondaryOnly" r.secondaryOnly hSecOnly,
    map_ok, wireToApaRecord]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeAPADocumentVal_encodeAPADocument (doc : APADocument)
    (hRecsValid : doc.records.all validAPARecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeAPADocumentVal (encodeAPADocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls⟩
  have hRecs : decodeList "records" decodeAPARecord (.jarr (recs.map encodeAPARecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeAPARecord_encodeAPARecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeAPADocument, decodeAPADocumentVal, reqObj, checkAllowedKeys, objField?,
    hRecs, hCls, hNotGt, bind_ok]

theorem decodeAPADocumentJson_encodeAPADocumentJson (b : JsonBounds) (doc : APADocument)
    (hBounds : withinAPAWireBounds b doc = true) :
    decodeAPADocumentJson b (encodeAPADocumentJson doc) = .ok doc := by
  simp only [withinAPAWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeAPADocumentJson encodeAPADocumentJson
  rw [parseJson_printJson b (encodeAPADocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeAPADocumentVal_encodeAPADocument doc hBounds.1.2 hBounds.2

theorem decodeStyleRequestJson_apa7_roundtrip (b : JsonBounds) (doc : APADocument)
    (hBounds : withinAPAWireBounds b doc = true) :
    decodeStyleRequestJson b (encodeAPADocumentJson doc) = .ok (.apa7 doc) := by
  simp only [withinAPAWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeAPADocumentJson
  rw [parseJson_printJson b (encodeAPADocument doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeAPADocumentVal_encodeAPADocument doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeAPADocument doc) =
      StyleRequest.apa7 <$> decodeAPADocumentVal (encodeAPADocument doc) := by
    unfold decodeStyleRequestVal
    simp only [encodeAPADocument, reqObj, objField?, bind_ok]
    rfl
  rw [bind_ok, hStep, hDoc]
  rfl

/-- APA 7th §9.29 omits publisher place: varying `publisherPlace` cannot affect the kernel record. -/
theorem wireToApaRecord_ignores_publisherPlace (w : WireAPARecord)
    (p1 p2 : Option CleanText) :
    wireToApaRecord { w with publisherPlace := p1 } =
    wireToApaRecord { w with publisherPlace := p2 } := rfl

theorem planAPADocument_ignores_publisherPlace
    (ws : List WireAPARecord) (w : WireAPARecord) (p1 p2 : Option CleanText)
    (clusters : List CitationCluster) :
    APA7.planDocument { records := ({ w with publisherPlace := p1 } :: ws).map wireToApaRecord, clusters } =
    APA7.planDocument { records := ({ w with publisherPlace := p2 } :: ws).map wireToApaRecord, clusters } := rfl

/-- APA 7th §9.16: when `isDynamicWeb = false`, varying `accessedDate` cannot affect `APA7.planDocument`. -/
theorem planAPADocument_ignores_accessedDate_when_not_dynamic
    (rs : List APARecord) (r : APARecord) (hNotDyn : r.isDynamicWeb = false)
    (a1 a2 : Option PartialDate) (clusters : List CitationCluster) :
    APA7.planDocument { records := { r with accessedDate := a1 } :: rs, clusters } =
    APA7.planDocument { records := { r with accessedDate := a2 } :: rs, clusters } := by
  simp [APA7.planDocument, APA7.stripStaticAccessed, hNotDyn]

theorem decodeStyleRequestJson_rejects_invalid_style :
    decodeStyleRequestJson defaultBounds "{\"style\":\"chicago\",\"records\":[]}" =
      .error (.invalidValue "style" "chicago") := rfl

theorem decodeStyleRequestJson_apa7_rejects_unknown_field :
    decodeStyleRequestJson defaultBounds "{\"style\":\"apa7\",\"records\":[],\"bogus\":1}" =
      .error (.unknownField "bogus") := rfl

theorem decodeStyleRequestJson_apa7_rejects_dup_key :
    decodeStyleRequestJson defaultBounds "{\"style\":\"apa7\",\"records\":[],\"records\":[]}" =
      .error (.duplicateKey "records") := rfl

theorem decodeStyleRequestJson_apa7_rejects_bidi :
    decodeStyleRequestJson defaultBounds
      "{\"style\":\"apa7\",\"records\":[{\"id\":\"r\\u202e1\",\"section\":\"10.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

end CampCite.Export.Proofs
