import CampCite.Export.WireCore

namespace CampCite.Export.Proofs

open CampCite.Core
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

theorem decodeList_map_ok_mem {α : Type} (field : String)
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

theorem bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem seq_ok {ε α β : Type} (f : α → β) (a : α) :
    (Except.ok f <*> Except.ok a : Except ε β) = .ok (f a) := rfl

theorem map_ok {ε α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl

theorem optFields_cons_some (k : String) (v : JsonVal) (rest : List (String × Option JsonVal)) :
    optFields ((k, some v) :: rest) = (k, v) :: optFields rest := rfl

theorem optFields_cons_none (k : String) (rest : List (String × Option JsonVal)) :
    optFields ((k, none) :: rest) = optFields rest := rfl

theorem checkAllowedKeys_optFields (allowed : List String)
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

theorem objField?_optFields_not_mem (k : String)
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

theorem objField?_optFields_ne (k k' : String) (mv : Option JsonVal)
    (rest : List (String × Option JsonVal)) (hNe : (k' == k) = false) :
    objField? (optFields ((k', mv) :: rest)) k = objField? (optFields rest) k := by
  cases mv with
  | none => rfl
  | some v =>
    rw [optFields_cons_some]
    simp [objField?, hNe]

theorem objField?_optFields_eq (k : String) (mv : Option JsonVal)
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

theorem optCleanField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option CleanText) (h : objField? kvs k = x.map (fun t => JsonVal.jstr t.val)) :
    optCleanField kvs k = .ok x := by
  unfold optCleanField
  rw [h]
  cases x with
  | none => rfl
  | some t => simp [reqClean_of_clean, map_ok]

theorem optNatField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option Nat) (h : objField? kvs k = x.map JsonVal.jnat) :
    optNatField kvs k = .ok x := by
  unfold optNatField
  rw [h]
  cases x <;> rfl

theorem optUrlField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option NormalizedUrl) (h : objField? kvs k = x.map (fun u => JsonVal.jstr u.raw.val)) :
    optUrlField kvs k = .ok x := by
  unfold optUrlField
  rw [h]
  cases x with
  | none => rfl
  | some u => simp [reqStr, normalizedUrl_ofString?_raw, bind_ok]

theorem optDoiField_of_map (kvs : List (String × JsonVal)) (k : String)
    (x : Option NormalizedUrl)
    (hDoi : (match x with | none => true | some u => u.isValidDoi) = true)
    (h : objField? kvs k = x.map (fun u => JsonVal.jstr u.raw.val)) :
    optDoiField kvs k = .ok x := by
  unfold optDoiField
  rw [h]
  cases x with
  | none => rfl
  | some u => simp [reqStr, normalizedUrl_ofString?_raw, bind_ok, hDoi]

theorem optBoolField_of_ite (kvs : List (String × JsonVal)) (k : String)
    (b : Bool) (h : objField? kvs k = if b then some (.jbool true) else none) :
    optBoolField kvs k false = .ok b := by
  unfold optBoolField
  rw [h]
  cases b <;> rfl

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

private theorem partialDateFields_lookup (d : PartialDate) :
    let kvs := optFields (encodePartialDateFields d)
    checkAllowedKeys ["year", "month", "day", "endYear", "endMonth", "endDay", "season", "circa"] kvs = .ok () ∧
    objField? kvs "year" = some (.jnat d.year) ∧
    objField? kvs "month" = d.month.map .jnat ∧
    objField? kvs "day" = d.day.map .jnat ∧
    objField? kvs "endYear" = d.endYear.map .jnat ∧
    objField? kvs "endMonth" = d.endMonth.map .jnat ∧
    objField? kvs "endDay" = d.endDay.map .jnat ∧
    objField? kvs "season" = d.season.map (fun t => .jstr t.val) ∧
    objField? kvs "circa" = (if d.circa then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields _ (encodePartialDateFields d) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodePartialDateFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodePartialDate_encodePartialDate (d : PartialDate) :
    decodePartialDate (encodePartialDate d) = .ok d := by
  have ⟨hKeys, hY, hM, hD, hEY, hEM, hED, hSea, hCirca⟩ := partialDateFields_lookup d
  have hYDec : reqNatField (optFields (encodePartialDateFields d)) "year" = .ok d.year := by
    simp [reqNatField, hY]
  unfold decodePartialDate encodePartialDate
  simp only [reqObj, bind_ok, hKeys, hYDec,
    optNatField_of_map _ "month" d.month hM,
    optNatField_of_map _ "day" d.day hD,
    optNatField_of_map _ "endYear" d.endYear hEY,
    optNatField_of_map _ "endMonth" d.endMonth hEM,
    optNatField_of_map _ "endDay" d.endDay hED,
    optCleanField_of_map _ "season" d.season hSea,
    optBoolField_of_ite _ "circa" d.circa hCirca]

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
  | custom text =>
    simp [encodeLocator, decodeLocator, reqObj, reqCleanField, objField?,
      checkAllowedKeys, reqClean_of_clean, bind_ok, map_ok]; rfl

private theorem personFields_lookup (p : Person) :
    let kvs := optFields (encodePersonFields p)
    checkAllowedKeys ["kind", "surname", "initials", "particle", "suffix", "role", "isStaticOrder", "isMononym"] kvs = .ok () ∧
    objField? kvs "kind" = some (.jstr "person") ∧
    objField? kvs "surname" = some (.jstr p.surname.val) ∧
    objField? kvs "initials" = some (.jstr p.initials.val) ∧
    objField? kvs "particle" = p.particle.map (fun t => .jstr t.val) ∧
    objField? kvs "suffix" = p.suffix.map (fun t => .jstr t.val) ∧
    objField? kvs "role" = some (encodeRole p.role) ∧
    objField? kvs "isStaticOrder" = (if p.isStaticOrder then some (.jbool true) else none) ∧
    objField? kvs "isMononym" = (if p.isMononym then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields _ (encodePersonFields p) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodePersonFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

private theorem orgFields_lookup (o : Organisation) :
    let kvs := optFields (encodeOrgFields o)
    checkAllowedKeys ["kind", "name", "shortName", "parentName"] kvs = .ok () ∧
    objField? kvs "kind" = some (.jstr "organisation") ∧
    objField? kvs "name" = some (.jstr o.name.val) ∧
    objField? kvs "shortName" = o.shortName.map (fun t => .jstr t.val) ∧
    objField? kvs "parentName" = o.parentName.map (fun t => .jstr t.val) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields _ (encodeOrgFields o) rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeOrgFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeContributor_encodeContributor (c : Contributor) :
    decodeContributor (encodeContributor c) = .ok c := by
  cases c with
  | person p =>
    have ⟨hKeys, hKind, hSur, hIni, hPart, hSuf, hRole, hStat, hMono⟩ := personFields_lookup p
    have hKindDec : reqCleanField (optFields (encodePersonFields p)) "kind" = .ok (CleanText.mkClean "person") := by
      simp [reqCleanField, hKind, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
    have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
    have hSurDec : reqCleanField (optFields (encodePersonFields p)) "surname" = .ok p.surname := by
      simp [reqCleanField, hSur, reqClean_of_clean]
    have hIniDec : reqCleanField (optFields (encodePersonFields p)) "initials" = .ok p.initials := by
      simp [reqCleanField, hIni, reqClean_of_clean]
    unfold decodeContributor encodeContributor
    simp only [reqObj, bind_ok, hKindDec, hPersonVal, hKeys, hSurDec, hIniDec,
      optCleanField_of_map _ "particle" p.particle hPart,
      optCleanField_of_map _ "suffix" p.suffix hSuf,
      hRole,
      optBoolField_of_ite _ "isStaticOrder" p.isStaticOrder hStat,
      optBoolField_of_ite _ "isMononym" p.isMononym hMono]
    cases hR : p.role <;>
      (simp [encodeRole, decodeRole, checkAllowedKeys, reqCleanField, objField?,
        reqClean_of_clean, bind_ok]; cases p; simp only at hR; subst hR; rfl)
  | organisation o =>
    have ⟨hKeys, hKind, hNm, hSh, hPar⟩ := orgFields_lookup o
    have hKindDec : reqCleanField (optFields (encodeOrgFields o)) "kind" = .ok (CleanText.mkClean "organisation") := by
      simp [reqCleanField, hKind, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
    have hOrgVal : (CleanText.mkClean "organisation").val = "organisation" := rfl
    have hNmDec : reqCleanField (optFields (encodeOrgFields o)) "name" = .ok o.name := by
      simp [reqCleanField, hNm, reqClean_of_clean]
    unfold decodeContributor encodeContributor
    simp only [reqObj, bind_ok, hKindDec, hOrgVal, hKeys, hNmDec,
      optCleanField_of_map _ "shortName" o.shortName hSh,
      optCleanField_of_map _ "parentName" o.parentName hPar]

theorem decodeClusterMode_encodeClusterMode (m : ClusterMode) :
    decodeClusterMode (encodeClusterMode m) = .ok m := by
  cases m <;> rfl

theorem encodeLocator_is_obj (l : Locator) :
    ∃ kvs, encodeLocator l = .jobj kvs := by
  cases l <;> exact ⟨_, rfl⟩

theorem encodeDateStatus_is_obj (ds : DateStatus) :
    ∃ kvs, encodeDateStatus ds = .jobj kvs := by
  cases ds <;> exact ⟨_, rfl⟩

theorem optContributorsField_of_ite (kvs : List (String × JsonVal)) (k : String)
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

theorem optLocatorField_of_map (kvs : List (String × JsonVal)) (loc : Option Locator)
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

theorem optPartialDateField_of_map (kvs : List (String × JsonVal)) (k : String)
    (d : Option PartialDate)
    (h : objField? kvs k = d.map encodePartialDate) :
    optPartialDateField kvs k = .ok d := by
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

theorem optDateStatusField_of_some (kvs : List (String × JsonVal)) (ds : DateStatus)
    (h : objField? kvs "date" = some (encodeDateStatus ds)) :
    optDateStatusField kvs "date" = .ok ds := by
  unfold optDateStatusField
  rw [h]
  rcases encodeDateStatus_is_obj ds with ⟨dkvs, hObj⟩
  rw [hObj]
  dsimp only
  rw [← hObj, decodeDateStatus_encodeDateStatus ds]

theorem optWorkTitleField_of_some (kvs : List (String × JsonVal)) (wt : WorkTitle)
    (h : objField? kvs "title" = some (encodeWorkTitle wt))
    (hLen : workTitleCharCount wt <= maxTitleChars) :
    optWorkTitleField kvs "title" = .ok wt := by
  unfold optWorkTitleField
  rw [h]
  exact decodeWorkTitle_encodeWorkTitle wt hLen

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
