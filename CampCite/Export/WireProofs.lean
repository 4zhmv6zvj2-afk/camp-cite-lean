import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WireSecurityProofs

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.CTR13
open CampCite.Export
open CampCite.Export.WireCore

-- Section code/parse & decodeSection round-trip across all 200 frozen CTRSection constructors

theorem decodeSection_encodeSection (sec : CTRSection) (hValid : validSection sec = true) :
    decodeSection (.jstr sec.code) = .ok sec := by
  cases sec with
  | g01 s => cases s <;> rfl
  | g02 s => cases s <;> rfl
  | g03 s => cases s <;> rfl
  | g04 => rfl
  | g05 s => cases s <;> rfl
  | g06 => rfl
  | g07 s => cases s <;> rfl
  | g08 s => cases s <;> rfl
  | g09 s => cases s <;> rfl
  | g10 s => cases s <;> rfl
  | g11 s => cases s <;> rfl
  | g12 => rfl
  | g13 => rfl
  | g14 => rfl
  | g15 => rfl
  | g16 => rfl
  | g17 s => cases s <;> rfl
  | g18 s => cases s <;> rfl
  | g19 s => cases s <;> rfl
  | g20 s => cases s <;> rfl
  | g21 s => cases s <;> rfl
  | g22 s => cases s <;> rfl
  | g23 s => cases s <;> rfl
  | g24 s => cases s <;> rfl
  | g25 s => cases s <;> rfl
  | g26 s => cases s <;> rfl
  | g27 s => cases s <;> rfl
  | g28 s => cases s <;> rfl
  | g29 => rfl
  | g30 => rfl
  | g31 => rfl
  | g32 => rfl
  | g33 s => cases s <;> rfl
  | explicitlyUnsupported sid =>
    simp only [validSection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hValid
    simp only [CTRSection.code, decodeSection, reqClean_of_clean, bind_ok, hValid.2, hValid.1, ↓reduceIte]

private theorem reqSectionField_of_some (kvs : List (String × JsonVal)) (sec : CTRSection)
    (h : objField? kvs "section" = some (.jstr sec.code)) (hValid : validSection sec = true) :
    reqSectionField kvs "section" = .ok sec := by
  unfold reqSectionField
  rw [h]
  exact decodeSection_encodeSection sec hValid

-- Lookup table for every field of `encodeRecord r`

private theorem recordFields_lookup (r : CTRRecord) :
    let kvs := optFields (encodeRecordFields r)
    checkAllowedKeys recordAllowedKeys kvs = .ok () ∧
    objField? kvs "id" = some (.jstr r.id.val) ∧
    objField? kvs "section" = some (.jstr r.ctrSection.code) ∧
    objField? kvs "creators" = (if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))) ∧
    objField? kvs "editors" = (if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))) ∧
    objField? kvs "date" = some (encodeDateStatus r.date) ∧
    objField? kvs "title" = some (encodeWorkTitle r.title) ∧
    objField? kvs "translatedTitle" = r.translatedTitle.map (fun t => .jstr t.val) ∧
    objField? kvs "containerTitle" = r.containerTitle.map (fun c => .jstr c.text.val) ∧
    objField? kvs "edition" = r.edition.map (fun t => .jstr t.val) ∧
    objField? kvs "volume" = r.volume.map (fun t => .jstr t.val) ∧
    objField? kvs "issue" = r.issue.map (fun t => .jstr t.val) ∧
    objField? kvs "series" = r.series.map (fun t => .jstr t.val) ∧
    objField? kvs "identifier" = r.identifier.map (fun t => .jstr t.val) ∧
    objField? kvs "publisher" = r.publisher.map (fun t => .jstr t.val) ∧
    objField? kvs "publisherPlace" = none ∧
    objField? kvs "translator" = r.translator.map (fun t => .jstr t.val) ∧
    objField? kvs "originalLanguage" = r.originalLanguage.map (fun t => .jstr t.val) ∧
    objField? kvs "narrator" = r.narrator.map (fun t => .jstr t.val) ∧
    objField? kvs "illustrator" = r.illustrator.map (fun t => .jstr t.val) ∧
    objField? kvs "reprintNote" = r.reprintNote.map (fun t => .jstr t.val) ∧
    objField? kvs "formatTag" = r.formatTag.map (fun t => .jstr t.val) ∧
    objField? kvs "medium" = r.medium.map (fun t => .jstr t.val) ∧
    objField? kvs "recipient" = r.recipient.map (fun t => .jstr t.val) ∧
    objField? kvs "jurisdiction" = r.jurisdiction.map (fun t => .jstr t.val) ∧
    objField? kvs "description" = r.description.map (fun t => .jstr t.val) ∧
    objField? kvs "venue" = r.venue.map (fun t => .jstr t.val) ∧
    objField? kvs "eventDate" = r.eventDate.map (fun t => .jstr t.val) ∧
    objField? kvs "collectionName" = r.collectionName.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = r.locator.map encodeLocator ∧
    objField? kvs "doi" = r.doi.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "url" = r.url.map (fun u => .jstr u.raw.val) ∧
    objField? kvs "accessedDate" = r.accessedDate.map encodePartialDate ∧
    objField? kvs "inTextOnly" = (if r.inTextOnly then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields recordAllowedKeys (encodeRecordFields r) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact objField?_optFields_not_mem _ (encodeRecordFields r) rfl
    | (unfold encodeRecordFields
       repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
       exact objField?_optFields_eq _ _ _ rfl)

theorem decodeRecord_encodeRecord (r : CTRRecord) (hRec : validRecordForWire r = true) :
    decodeRecord (encodeRecord r) = .ok r := by
  simp only [validRecordForWire, Bool.and_eq_true, decide_eq_true_eq] at hRec
  have hSec : validSection r.ctrSection = true := hRec.1.1
  have hTitleLen : workTitleCharCount r.title <= maxTitleChars := hRec.1.2
  have hDoiValid : (match r.doi with | none => true | some u => u.isValidDoi) = true := hRec.2
  have ⟨hKeys, hId, hSecF, hCreators, hEditors, hDate, hTitle, hTransTitle, hCont, hEd, hVol,
        hIss, hSer, hIdent, hPub, hPlace, hTr, hLang, hNarr, hIll, hRepr, hTag, hMed, hRecip,
        hJur, hDesc, hVen, hEv, hColl, hLoc, hDoi, hUrl, hAcc, hInText⟩ := recordFields_lookup r
  have hIdDec : reqCleanField (optFields (encodeRecordFields r)) "id" = .ok r.id := by
    simp [reqCleanField, hId, reqClean_of_clean]
  have hPlaceDec : optCleanField (optFields (encodeRecordFields r)) "publisherPlace" = .ok none := by
    simp [optCleanField, hPlace]
  have hContVal : optCleanField (optFields (encodeRecordFields r)) "containerTitle" =
      .ok (r.containerTitle.map ContainerTitle.text) := by
    apply optCleanField_of_map; rw [hCont]; cases r.containerTitle <;> rfl
  unfold decodeRecord decodeWireRecord encodeRecord
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    reqSectionField_of_some _ r.ctrSection hSecF hSec,
    optContributorsField_of_ite _ "creators" r.creators hCreators,
    optContributorsField_of_ite _ "editors" r.editors hEditors,
    optDateStatusField_of_some _ r.date hDate,
    optWorkTitleField_of_some _ r.title hTitle hTitleLen,
    optCleanField_of_map _ "translatedTitle" r.translatedTitle hTransTitle,
    hContVal,
    optCleanField_of_map _ "edition" r.edition hEd,
    optCleanField_of_map _ "volume" r.volume hVol,
    optCleanField_of_map _ "issue" r.issue hIss,
    optCleanField_of_map _ "series" r.series hSer,
    optCleanField_of_map _ "identifier" r.identifier hIdent,
    optCleanField_of_map _ "publisher" r.publisher hPub,
    hPlaceDec,
    optCleanField_of_map _ "translator" r.translator hTr,
    optCleanField_of_map _ "originalLanguage" r.originalLanguage hLang,
    optCleanField_of_map _ "narrator" r.narrator hNarr,
    optCleanField_of_map _ "illustrator" r.illustrator hIll,
    optCleanField_of_map _ "reprintNote" r.reprintNote hRepr,
    optCleanField_of_map _ "formatTag" r.formatTag hTag,
    optCleanField_of_map _ "medium" r.medium hMed,
    optCleanField_of_map _ "recipient" r.recipient hRecip,
    optCleanField_of_map _ "jurisdiction" r.jurisdiction hJur,
    optCleanField_of_map _ "description" r.description hDesc,
    optCleanField_of_map _ "venue" r.venue hVen,
    optCleanField_of_map _ "eventDate" r.eventDate hEv,
    optCleanField_of_map _ "collectionName" r.collectionName hColl,
    optLocatorField_of_map _ r.locator hLoc,
    optDoiField_of_map _ "doi" r.doi hDoiValid hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optPartialDateField_of_map _ "accessedDate" r.accessedDate hAcc,
    optBoolField_of_ite _ "inTextOnly" r.inTextOnly hInText,
    map_ok, wireToCtrRecord]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

theorem decodeDocumentVal_encodeDocument (doc : CitationDocument)
    (hRecsValid : doc.records.all validRecordForWire = true)
    (hItemsBound : totalClusterItems doc.clusters <= maxTotalClusterItems) :
    decodeDocumentVal (encodeDocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls, listAll, strictAcc, forceAccDoi⟩
  have hRecs : decodeList "records" decodeRecord (.jarr (recs.map encodeRecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeRecord_encodeRecord r (List.all_eq_true.mp hRecsValid r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  dsimp only at hItemsBound
  have hNotGt : ¬(totalClusterItems cls > maxTotalClusterItems) := by omega
  simp [encodeDocument, decodeDocumentVal, reqObj, checkAllowedKeys, objField?,
    optBoolField, hRecs, hCls, hNotGt, bind_ok]

/-- Full end-to-end bounded JSON string round-trip proof (`printJson`/`parseJson` + `encodeDocument`/`decodeDocumentVal`). -/
theorem decodeDocumentJson_encodeDocumentJson (b : JsonBounds) (doc : CitationDocument)
    (hBounds : withinWireBounds b doc = true) :
    decodeDocumentJson b (encodeDocumentJson doc) = .ok doc := by
  simp only [withinWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeDocumentJson encodeDocumentJson
  rw [parseJson_printJson b (encodeDocument doc) hBounds.1.1.1 hBounds.1.1.2]
  exact decodeDocumentVal_encodeDocument doc hBounds.1.2 hBounds.2

end CampCite.Export.Proofs
