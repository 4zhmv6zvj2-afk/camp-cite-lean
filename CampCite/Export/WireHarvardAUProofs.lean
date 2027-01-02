import CampCite.HarvardAU.Plan
import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireDispatch

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.HarvardAU
open CampCite.Export
open CampCite.Export.WireCore

theorem decodeHarvardAUSection_encodeHarvardAUSection (sec : HarvardAUSection)
    (hValid : validHarvardAUSection sec = true) :
    decodeHarvardAUSection (.jstr sec.code) = .ok sec := by
  cases sec with
  | explicitlyUnsupported sid =>
    simp only [validHarvardAUSection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [HarvardAUSection.code, decodeHarvardAUSection, reqClean_of_clean, bind_ok,
      hValid.2, hValid.1, ↓reduceIte]
  | _ => rfl

private theorem reqHarvardAUSectionField_of_some (kvs : List (String × JsonVal))
    (sec : HarvardAUSection) (h : objField? kvs "section" = some (.jstr sec.code))
    (hValid : validHarvardAUSection sec = true) :
    reqHarvardAUSectionField kvs "section" = .ok sec := by
  unfold reqHarvardAUSectionField
  rw [h]
  exact decodeHarvardAUSection_encodeHarvardAUSection sec hValid

private theorem optOptWorkTitleFieldAU_of_map (kvs : List (String × JsonVal)) (k : String)
    (wtOpt : Option WorkTitle) (hLim : optTitleWithinLimitAU wtOpt = true)
    (h : objField? kvs k = wtOpt.map encodeWorkTitle) :
    optOptWorkTitleFieldAU kvs k = .ok wtOpt := by
  unfold optOptWorkTitleFieldAU
  rw [h]
  cases wtOpt with
  | none => rfl
  | some wt =>
    simp only [optTitleWithinLimitAU, decide_eq_true_eq] at hLim
    simp only [Option.map_some, encodeWorkTitle]
    have hRt := decodeWorkTitle_encodeWorkTitle wt hLim
    simp only [encodeWorkTitle] at hRt
    rw [hRt]
    rfl

private theorem optCleanListFieldAU_of_ite (kvs : List (String × JsonVal)) (k : String)
    (xs : List CleanText)
    (h : objField? kvs k = if xs.isEmpty then none else some (.jarr (xs.map (fun t => JsonVal.jstr t.val)))) :
    optCleanListFieldAU kvs k = .ok xs := by
  unfold optCleanListFieldAU
  rw [h]
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact decodeList_map_ok k (fun t => JsonVal.jstr t.val) (reqClean k) (reqClean_of_clean k) (x :: rest)

private theorem harvardAURecordFields_lookup (r : HarvardAURecord) :
    let kvs := optFields (encodeHarvardAURecordFields r)
    checkAllowedKeys harvardAURecordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.harvardSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "translators" = (if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))) ∧
    objField? kvs "otherContributors" = (if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))) ∧
    objField? kvs "hasEtAl" = (if r.hasEtAl then some (.jbool true) else none) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "conferenceDate" = r.conferenceDate.map encodePartialDate ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "titlePreserveCase" = (if r.titlePreserveCase then some (.jbool true) else none) ∧
    objField? kvs "shortTitle" = r.shortTitle.map encodeWorkTitle ∧
    objField? kvs "translatedTitle" = r.translatedTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "containerPreserveCase" = (if r.containerPreserveCase then some (.jbool true) else none) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "supplement" = r.supplement.map (fun t => .jstr t.val) ∧
    objField? kvs "articleNumber" = r.articleNumber.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = r.publisherPlace.map (fun t => .jstr t.val) ∧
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
    objField? kvs "inTextOnly" = (if r.inTextOnly then some (.jbool true) else none) ∧
    objField? kvs "secondaryOnly" = (if r.secondaryOnly then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields harvardAURecordAllowedKeys (encodeHarvardAURecordFields r) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeHarvardAURecordFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeHarvardAURecord_encodeHarvardAURecord (r : HarvardAURecord)
    (hRec : validHarvardAURecordForWire r = true) :
    decodeHarvardAURecord (encodeHarvardAURecord r) = .ok r := by
  simp only [validHarvardAURecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validHarvardAUSection r.harvardSection = true := hRec.1.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.1.2
  have hShortLim : optTitleWithinLimitAU r.shortTitle = true := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCr, hEd, hTr, hOth, hEtAl, hDate, hCDate, hTitle, hTPres,
        hShort, hTrans, hCont, hCPres, hEdn, hVol, hIss, hSupp, hArt,
        hLoc, hPub, hPlace, hInst, hArch, hArchId, hRep, hVer, hGenre, hDesc, hHandle, hPart,
        hConfN, hConfL, hJur, hLeg, hCourt, hDoi, hUrl, hArxiv, hAcc, hDyn, hInText, hSecOnly⟩ :=
    harvardAURecordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeHarvardAURecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hContVal : optCleanField (optFields (encodeHarvardAURecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeHarvardAURecord encodeHarvardAURecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqHarvardAUSectionField_of_some _ r.harvardSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCr,
    optContributorsField_of_ite _ "editors" r.editors hEd,
    optContributorsField_of_ite _ "translators" r.translators hTr,
    optContributorsField_of_ite _ "otherContributors" r.otherContributors hOth,
    optBoolField_of_ite _ "hasEtAl" r.hasEtAl hEtAl,
    optDateStatusField_of_some _ r.date hDate,
    optPartialDateField_of_map _ "conferenceDate" r.conferenceDate hCDate,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optBoolField_of_ite _ "titlePreserveCase" r.titlePreserveCase hTPres,
    optOptWorkTitleFieldAU_of_map _ "shortTitle" r.shortTitle hShortLim hShort,
    optCleanField_of_map _ "translatedTitle" r.translatedTitle hTrans,
    hContVal,
    optBoolField_of_ite _ "containerPreserveCase" r.containerPreserveCase hCPres,
    optCleanField_of_map _ "edition" r.edition hEdn,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "supplement" r.supplement hSupp,
    optCleanField_of_map _ "articleNumber" r.articleNumber hArt,
    optLocatorField_of_map _ r.locator hLoc,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    optCleanField_of_map _ "publisherPlace" r.publisherPlace hPlace,
    optCleanField_of_map _ "institution" r.institution hInst,
    optCleanField_of_map _ "archive" r.archive hArch,
    optCleanField_of_map _ "archiveId" r.archiveId hArchId,
    optCleanField_of_map _ "reportNumber" r.reportNumber hRep,
    optCleanField_of_map _ "version" r.version hVer,
    optCleanField_of_map _ "genre" r.genre hGenre,
    optCleanListFieldAU_of_ite _ "descriptors" r.descriptors hDesc,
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
    optBoolField_of_ite _ "inTextOnly" r.inTextOnly hInText,
    optBoolField_of_ite _ "secondaryOnly" r.secondaryOnly hSecOnly]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeHarvardAUDocumentVal_encodeHarvardAUDocument (doc : HarvardAUDocument)
    (hRecsValid : doc.records.all validHarvardAURecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeHarvardAUDocumentVal (encodeHarvardAUDocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls⟩
  have hRecs : decodeList "records" decodeHarvardAURecord
      (.jarr (recs.map encodeHarvardAURecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeHarvardAURecord_encodeHarvardAURecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeHarvardAUDocument, decodeHarvardAUDocumentVal, reqObj, checkAllowedKeys, objField?,
    hRecs, hCls, hNotGt, bind_ok]

theorem decodeHarvardAUDocumentJson_encodeHarvardAUDocumentJson (b : JsonBounds)
    (doc : HarvardAUDocument) (hBounds : withinHarvardAUWireBounds b doc = true) :
    decodeHarvardAUDocumentJson b (encodeHarvardAUDocumentJson doc) = .ok doc := by
  simp only [withinHarvardAUWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeHarvardAUDocumentJson encodeHarvardAUDocumentJson
  rw [parseJson_printJson b (encodeHarvardAUDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeHarvardAUDocumentVal_encodeHarvardAUDocument doc hBounds.1.2 hBounds.2

theorem decodeStyleRequestJson_harvardAU_roundtrip (b : JsonBounds) (doc : HarvardAUDocument)
    (hBounds : withinHarvardAUWireBounds b doc = true) :
    decodeStyleRequestJson b (encodeHarvardAUDocumentJson doc) = .ok (.harvardAU doc) := by
  simp only [withinHarvardAUWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeStyleRequestJson encodeHarvardAUDocumentJson
  rw [parseJson_printJson b (encodeHarvardAUDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  have hDoc := decodeHarvardAUDocumentVal_encodeHarvardAUDocument doc hBounds.1.2 hBounds.2
  have hStep : decodeStyleRequestVal (encodeHarvardAUDocument doc) =
      StyleRequest.harvardAU <$> decodeHarvardAUDocumentVal (encodeHarvardAUDocument doc) := by
    unfold decodeStyleRequestVal
    simp only [encodeHarvardAUDocument, reqObj, objField?, bind_ok]
    rfl
  rw [bind_ok, hStep, hDoc]
  rfl

theorem decodeStyleRequestJson_harvardAU_rejects_unknown_field :
    decodeStyleRequestJson defaultBounds "{\"style\":\"harvard_au\",\"records\":[],\"bogus\":1}" =
      .error (.unknownField "bogus") := rfl

theorem decodeStyleRequestJson_harvardAU_rejects_dup_key :
    decodeStyleRequestJson defaultBounds "{\"style\":\"harvard_au\",\"records\":[],\"records\":[]}" =
      .error (.duplicateKey "records") := rfl

theorem decodeStyleRequestJson_harvardAU_rejects_bidi :
    decodeStyleRequestJson defaultBounds
      "{\"style\":\"harvard_au\",\"records\":[{\"id\":\"r\\u202e1\",\"section\":\"unsw_book\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem decodeStyleRequestJson_harvardAU_rejects_ctr_section :
    decodeStyleRequestJson defaultBounds
      "{\"style\":\"harvard_au\",\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\"}]}" =
      .error (.invalidValue "section" "G1.1") := rfl

end CampCite.Export.Proofs
