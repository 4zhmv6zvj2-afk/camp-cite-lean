import CampCite.Export.WireCodec

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.CTR13
open CampCite.Export
open CampCite.Export.WireCore

theorem reqClean_of_clean (field : String) (t : CleanText) :
    reqClean field (.jstr t.val) = .ok t := by
  simp only [reqClean, reqStr, Bind.bind, Except.bind, CleanText.ofString?, CleanText.ofChars?,
    CleanText.val, String.toList_ofList, t.clean, ↓reduceDIte]

theorem normalizedUrl_ofString?_raw (u : NormalizedUrl) :
    NormalizedUrl.ofString? u.raw.val = some u := by
  rcases u with ⟨raw, hDot, hScheme⟩
  simp only [NormalizedUrl.ofString?, CleanText.ofString?, CleanText.ofChars?, CleanText.val,
    String.toList_ofList, raw.clean, hDot, hScheme, ↓reduceDIte]

theorem decodeList_map_ok {α : Type} (field : String)
    (enc : α → JsonVal) (dec : JsonVal → Except WireError α)
    (hRt : ∀ x, dec (enc x) = .ok x) (xs : List α) :
    decodeList field dec (.jarr (xs.map enc)) = .ok xs := by
  unfold decodeList
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.mapM_cons, hRt x, ih]
    rfl

theorem bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem seq_ok {ε α β : Type} (f : α → β) (a : α) :
    (Except.ok f <*> Except.ok a : Except ε β) = .ok (f a) := rfl

theorem map_ok {ε α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl

theorem decodeTitleToken_encodeTitleToken (t : TitleToken) :
    decodeTitleToken (encodeTitleToken t) = .ok t := by
  cases t <;>
    (simp [encodeTitleToken, decodeTitleToken, checkAllowedKeys, reqObj,
      reqCleanField, objField?, reqClean_of_clean, bind_ok]; rfl)

theorem decodeWorkTitle_encodeWorkTitle (wt : WorkTitle)
    (hLen : workTitleCharCount wt <= maxTitleChars) :
    decodeWorkTitle (encodeWorkTitle wt) = .ok wt := by
  rcases wt with ⟨toks⟩
  have hNotGt : ¬(workTitleCharCount { tokens := toks } > maxTitleChars) := by omega
  simp only [encodeWorkTitle, decodeWorkTitle,
    decodeList_map_ok "title" encodeTitleToken decodeTitleToken decodeTitleToken_encodeTitleToken,
    bind_ok, hNotGt, ↓reduceIte]

theorem decodeRole_encodeRole (r : ContributorRole) :
    decodeRole (encodeRole r) = .ok r := by
  cases r with
  | author => rfl
  | editor => rfl
  | translator => rfl
  | compiler => rfl
  | illustrator => rfl
  | narrator => rfl
  | custom lbl =>
    simp [encodeRole, decodeRole, checkAllowedKeys, reqCleanField, objField?, reqClean_of_clean, bind_ok]

theorem decodePartialDate_encodePartialDate (d : PartialDate) :
    decodePartialDate (encodePartialDate d) = .ok d := by
  rcases d with ⟨y, m, day, ey, sea⟩
  cases m <;> cases day <;> cases ey <;> cases sea <;>
    simp [encodePartialDate, decodePartialDate, optFields, checkAllowedKeys, reqObj,
      reqNatField, optNatField, optCleanField, objField?, reqClean_of_clean, bind_ok, map_ok]

theorem decodeDateStatus_encodeDateStatus (ds : DateStatus) :
    decodeDateStatus (encodeDateStatus ds) = .ok ds := by
  cases ds with
  | published d =>
    simp [encodeDateStatus, decodeDateStatus, reqObj, reqCleanField, objField?,
      checkAllowedKeys, decodePartialDate_encodePartialDate, bind_ok, map_ok]
    rfl
  | inPress => rfl
  | forthcoming => rfl
  | advanceOnline d =>
    simp [encodeDateStatus, decodeDateStatus, reqObj, reqCleanField, objField?,
      checkAllowedKeys, decodePartialDate_encodePartialDate, bind_ok, map_ok]
    rfl
  | noDate => rfl

theorem decodeLocator_encodeLocator (loc : Locator) :
    decodeLocator (encodeLocator loc) = .ok loc := by
  cases loc with
  | single p =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, reqNatField, objField?,
      checkAllowedKeys, bind_ok, map_ok]; rfl
  | numericRange s f =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, reqNatField, objField?,
      checkAllowedKeys, bind_ok, map_ok, seq_ok]; rfl
  | alphaRange s f =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok, seq_ok]; rfl
  | roman v =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl
  | list ps =>
    have hPs : decodeList "pages" (reqClean "pages") (.jarr (ps.map (fun t => JsonVal.jstr t.val))) = .ok ps :=
      decodeList_map_ok "pages" (fun t => JsonVal.jstr t.val) (reqClean "pages") (reqClean_of_clean "pages") ps
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, hPs, bind_ok, map_ok]; rfl
  | articleNumber n =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl
  | para s f =>
    cases f <;>
      (simp [encodeLocator, decodeLocator, optFields, reqObj, reqCleanField, reqNatField,
        optNatField, objField?, checkAllowedKeys, bind_ok, map_ok, seq_ok]; rfl)
  | statute pin =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl
  | timestamp ts =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl
  | actSceneLine act scene line =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok, seq_ok]; rfl

theorem decodeContributor_encodeContributor (c : Contributor) :
    decodeContributor (encodeContributor c) = .ok c := by
  cases c with
  | person p =>
    rcases p with ⟨sur, ini, part, suf, role⟩
    cases part <;> cases suf <;> cases role <;>
      (simp [encodeContributor, decodeContributor, encodeRole, decodeRole, optFields, reqObj,
        reqCleanField, optCleanField, objField?, checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok];
       try rfl)
  | organisation o =>
    rcases o with ⟨nm, sh⟩
    cases sh <;>
      (simp [encodeContributor, decodeContributor, optFields, reqObj, reqCleanField,
        optCleanField, objField?, checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl)

theorem decodeClusterMode_encodeClusterMode (m : ClusterMode) :
    decodeClusterMode (encodeClusterMode m) = .ok m := by
  cases m <;> rfl

theorem encodeLocator_is_obj (l : Locator) :
    ∃ kvs, encodeLocator l = .jobj kvs := by
  cases l <;> exact ⟨_, rfl⟩

theorem encodeDateStatus_is_obj (ds : DateStatus) :
    ∃ kvs, encodeDateStatus ds = .jobj kvs := by
  cases ds <;> exact ⟨_, rfl⟩

theorem decodeCitationItem_encodeCitationItem (item : CitationItem) :
    decodeCitationItem (encodeCitationItem item) = .ok item := by
  rcases item with ⟨rid, pre, suf, loc, sup, sec⟩
  cases loc with
  | none =>
    cases pre <;> cases suf <;> cases sup <;> cases sec <;>
      simp [encodeCitationItem, decodeCitationItem, optFields, reqObj, reqCleanField,
        optCleanField, optBoolField, objField?, checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]
  | some l =>
    have hDec := decodeLocator_encodeLocator l
    rcases encodeLocator_is_obj l with ⟨kvs, hObj⟩
    cases pre <;> cases suf <;> cases sup <;> cases sec <;>
      (simp [encodeCitationItem, decodeCitationItem, optFields, reqObj, reqCleanField,
        optCleanField, optBoolField, objField?, checkAllowedKeys, reqClean_of_clean,
        hObj, bind_ok, map_ok];
       rw [← hObj, hDec]; rfl)

theorem decodeCluster_encodeCluster (c : CitationCluster) :
    decodeCluster (encodeCluster c) = .ok c := by
  rcases c with ⟨cid, mode, items⟩
  have hItems :=
    decodeList_map_ok "items" encodeCitationItem decodeCitationItem
      decodeCitationItem_encodeCitationItem items
  simp [encodeCluster, decodeCluster, reqObj, reqCleanField, objField?,
    checkAllowedKeys, reqClean_of_clean, decodeClusterMode_encodeClusterMode, hItems, bind_ok]

end CampCite.Export.Proofs
