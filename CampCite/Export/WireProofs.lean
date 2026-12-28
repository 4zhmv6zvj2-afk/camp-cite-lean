import CampCite.Export.JsonProofs
import CampCite.Export.WireCoreProofs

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

-- Algebraic optFields / objField? helpers avoiding case explosion on CTRRecord's 32 fields

private theorem optFields_cons_some (k : String) (v : JsonVal) (rest : List (String × Option JsonVal)) :
    optFields ((k, some v) :: rest) = (k, v) :: optFields rest := rfl

private theorem optFields_cons_none (k : String) (rest : List (String × Option JsonVal)) :
    optFields ((k, none) :: rest) = optFields rest := rfl

private theorem checkAllowedKeys_optFields (allowed : List String)
    (xs : List (String × Option JsonVal))
    (hSub : xs.all (fun p => allowed.contains p.1) = true) :
    checkAllowedKeys allowed (optFields xs) = .ok () := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, mv⟩
    simp only [List.all_cons, Bool.and_eq_true] at hSub
    cases mv with
    | none =>
      rw [optFields_cons_none]
      exact ih hSub.2
    | some v =>
      rw [optFields_cons_some]
      unfold checkAllowedKeys
      simp only [List.find?_cons, hSub.1, Bool.not_true]
      exact ih hSub.2

private theorem objField?_optFields_not_mem (k : String)
    (xs : List (String × Option JsonVal))
    (hNotIn : xs.all (fun p => p.1 != k) = true) :
    objField? (optFields xs) k = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', mv⟩
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hNotIn
    cases mv with
    | none =>
      rw [optFields_cons_none]
      exact ih (by simpa [bne_iff_ne] using hNotIn.2)
    | some v =>
      rw [optFields_cons_some]
      have hBeq : (k' == k) = false := beq_false_of_ne hNotIn.1
      unfold objField?
      simp only [List.find?_cons, hBeq]
      exact ih (by simpa [bne_iff_ne] using hNotIn.2)

private theorem objField?_optFields_ne (k k' : String) (mv : Option JsonVal)
    (rest : List (String × Option JsonVal)) (hNe : (k' == k) = false) :
    objField? (optFields ((k', mv) :: rest)) k = objField? (optFields rest) k := by
  cases mv with
  | none => rfl
  | some v =>
    rw [optFields_cons_some]
    simp [objField?, hNe]

private theorem objField?_optFields_eq (k : String) (mv : Option JsonVal)
    (rest : List (String × Option JsonVal))
    (hNotIn : rest.all (fun p => p.1 != k) = true) :
    objField? (optFields ((k, mv) :: rest)) k = mv := by
  cases mv with
  | some v =>
    rw [optFields_cons_some]
    simp [objField?]
  | none =>
    rw [optFields_cons_none]
    exact objField?_optFields_not_mem k rest hNotIn

private theorem optCleanField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option CleanText) (h : objField? kvs k = x.map (fun t => JsonVal.jstr t.val)) :
    optCleanField kvs k = .ok x := by
  unfold optCleanField
  rw [h]
  cases x with
  | none => rfl
  | some t => simp [reqClean_of_clean, map_ok]

private theorem optUrlField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option NormalizedUrl) (h : objField? kvs k = x.map (fun u => JsonVal.jstr u.raw.val)) :
    optUrlField kvs k = .ok x := by
  unfold optUrlField
  rw [h]
  cases x with
  | none => rfl
  | some u => simp [reqStr, normalizedUrl_ofString?_raw, bind_ok]

private theorem optBoolField_of_ite (kvs : List (String × JsonVal)) (k : String)
    (b : Bool) (h : objField? kvs k = if b then some (.jbool true) else none) :
    optBoolField kvs k false = .ok b := by
  unfold optBoolField
  rw [h]
  cases b <;> rfl

private theorem optContributorsField_of_ite (kvs : List (String × JsonVal)) (k : String)
    (cs : List Contributor)
    (h : objField? kvs k = if cs.isEmpty then none else some (.jarr (cs.map encodeContributor))) :
    optContributorsField kvs k = .ok cs := by
  unfold optContributorsField
  rw [h]
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact decodeList_map_ok k encodeContributor decodeContributor
      decodeContributor_encodeContributor (c :: rest)

private theorem optLocatorField_of_map (kvs : List (String × JsonVal)) (loc : Option Locator)
    (h : objField? kvs "locator" = loc.map encodeLocator) :
    optLocatorField kvs "locator" = .ok loc := by
  unfold optLocatorField
  rw [h]
  cases loc with
  | none => rfl
  | some l =>
    rcases encodeLocator_is_obj l with ⟨lkvs, hObj⟩
    simp only [Option.map_some, hObj]
    rw [← hObj, decodeLocator_encodeLocator l]
    rfl

private theorem optPartialDateField_of_map (kvs : List (String × JsonVal)) (d : Option PartialDate)
    (h : objField? kvs "accessedDate" = d.map encodePartialDate) :
    optPartialDateField kvs "accessedDate" = .ok d := by
  unfold optPartialDateField
  rw [h]
  cases d with
  | none => rfl
  | some pd =>
    simp only [Option.map_some, encodePartialDate]
    have hRt := decodePartialDate_encodePartialDate pd
    simp only [encodePartialDate] at hRt
    rw [hRt]
    rfl

private theorem optDateStatusField_of_some (kvs : List (String × JsonVal)) (ds : DateStatus)
    (h : objField? kvs "date" = some (encodeDateStatus ds)) :
    optDateStatusField kvs "date" = .ok ds := by
  unfold optDateStatusField
  rw [h]
  rcases encodeDateStatus_is_obj ds with ⟨dkvs, hObj⟩
  rw [hObj]
  dsimp only
  rw [← hObj, decodeDateStatus_encodeDateStatus ds]

private theorem optWorkTitleField_of_some (kvs : List (String × JsonVal)) (wt : WorkTitle)
    (h : objField? kvs "title" = some (encodeWorkTitle wt)) :
    optWorkTitleField kvs "title" = .ok wt := by
  unfold optWorkTitleField
  rw [h]
  exact decodeWorkTitle_encodeWorkTitle wt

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

theorem decodeRecord_encodeRecord (r : CTRRecord) (hSec : validSection r.ctrSection = true) :
    decodeRecord (encodeRecord r) = .ok r := by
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
    optWorkTitleField_of_some _ r.title hTitle,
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
    optUrlField_of_map _ "doi" r.doi hDoi,
    optUrlField_of_map _ "url" r.url hUrl,
    optPartialDateField_of_map _ r.accessedDate hAcc,
    optBoolField_of_ite _ "inTextOnly" r.inTextOnly hInText,
    map_ok, wireToCtrRecord]
  have hContId : Option.map (fun t => ({ text := t } : ContainerTitle))
      (Option.map ContainerTitle.text r.containerTitle) = r.containerTitle := by
    cases r.containerTitle with
    | none => rfl
    | some c => cases c; rfl
  rw [hContId]

private theorem decodeList_map_ok_mem {α : Type} (field : String)
    (enc : α → JsonVal) (dec : JsonVal → Except WireError α)
    (xs : List α) (hRt : ∀ x ∈ xs, dec (enc x) = .ok x) :
    decodeList field dec (.jarr (xs.map enc)) = .ok xs := by
  unfold decodeList
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := hRt x (by simp)
    have hRest := ih (fun y hy => hRt y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.mapM_cons, hx, hRest]
    rfl

theorem decodeDocumentVal_encodeDocument (doc : CitationDocument)
    (hSecs : doc.records.all (fun r => validSection r.ctrSection) = true) :
    decodeDocumentVal (encodeDocument doc) = .ok doc := by
  rcases doc with ⟨recs, cls, listAll, strictAcc⟩
  have hRecs : decodeList "records" decodeRecord (.jarr (recs.map encodeRecord)) = .ok recs := by
    apply decodeList_map_ok_mem
    intro r hr
    exact decodeRecord_encodeRecord r (List.all_eq_true.mp hSecs r hr)
  have hCls : decodeList "clusters" decodeCluster (.jarr (cls.map encodeCluster)) = .ok cls :=
    decodeList_map_ok "clusters" encodeCluster decodeCluster decodeCluster_encodeCluster cls
  simp [encodeDocument, decodeDocumentVal, reqObj, checkAllowedKeys, objField?,
    optBoolField, hRecs, hCls, bind_ok]

/-- Full end-to-end bounded JSON string round-trip proof (`printJson`/`parseJson` + `encodeDocument`/`decodeDocumentVal`). -/
theorem decodeDocumentJson_encodeDocumentJson (b : JsonBounds) (doc : CitationDocument)
    (hBounds : withinWireBounds b doc = true) :
    decodeDocumentJson b (encodeDocumentJson doc) = .ok doc := by
  simp only [withinWireBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  unfold decodeDocumentJson encodeDocumentJson
  rw [parseJson_printJson b (encodeDocument doc) hBounds.1.1 hBounds.1.2]
  exact decodeDocumentVal_encodeDocument doc hBounds.2

-- Bounded parser & security rejection theorems

theorem parseJson_rejects_oversized (b : JsonBounds) (s : String)
    (hBig : s.utf8ByteSize > b.maxBytes) :
    parseJson b s = .error .inputTooLarge := by
  unfold parseJson
  simp [hBig]

theorem parseJson_rejects_depth_zero_obj (b : JsonBounds)
    (hDepth : b.maxDepth = 0) (hBytes : b.maxBytes ≥ 2) :
    parseJson b "{}" = .error .depthExceeded := by
  unfold parseJson
  have hNotGt : ¬("{}".utf8ByteSize > b.maxBytes) := by
    have : "{}".utf8ByteSize = 2 := rfl
    omega
  have hSkip : skipWs ['{', '}'] = ['{', '}'] := rfl
  simp [hNotGt, hDepth, parseVal, hSkip]

theorem parseJson_rejects_duplicate_key :
    parseJson defaultBounds "{\"a\":1,\"a\":2}" = .error (.duplicateKey "a") := rfl

theorem decodeDocumentJson_rejects_bidi_escape :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r\\u202e1\",\"section\":\"G1.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem decodeDocumentJson_rejects_nul_escape :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r\\u00001\",\"section\":\"G1.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem decodeDocumentJson_rejects_trailing_dot_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"url\":\"https://example.org/book.\"}]}" =
      .error (.invalidUrl "url") := rfl

theorem decodeDocumentJson_rejects_unknown_field :
    decodeDocumentJson defaultBounds "{\"records\":[],\"bogus\":1}" =
      .error (.unknownField "bogus") := rfl

theorem decodeDocumentJson_rejects_string_too_long :
    parseJson { defaultBounds with maxStringLen := 3 } "\"abcd\"" =
      .error .stringTooLong := rfl

theorem decodeDocumentJson_rejects_collection_too_large :
    parseJson { defaultBounds with maxElements := 2 } "[1,2,3]" =
      .error .collectionTooLarge := rfl

end CampCite.Export.Proofs
