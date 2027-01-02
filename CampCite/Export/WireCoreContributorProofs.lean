import CampCite.Export.WireCoreProofs

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.Export
open CampCite.Export.WireCore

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

private theorem personFields_lookup (p : Person) :
    let kvs := optFields (encodePersonFields p)
    checkAllowedKeys ["kind", "surname", "initials", "givenName", "particle", "suffix", "role", "isStaticOrder", "isMononym"] kvs = .ok () ∧
    objField? kvs "kind" = some (.jstr "person") ∧
    objField? kvs "surname" = some (.jstr p.surname.val) ∧
    objField? kvs "initials" = some (.jstr p.initials.val) ∧
    objField? kvs "givenName" = p.givenName.map (fun t => .jstr t.val) ∧
    objField? kvs "particle" = p.particle.map (fun t => .jstr t.val) ∧
    objField? kvs "suffix" = p.suffix.map (fun t => .jstr t.val) ∧
    objField? kvs "role" = some (encodeRole p.role) ∧
    objField? kvs "isStaticOrder" = (if p.isStaticOrder then some (.jbool true) else none) ∧
    objField? kvs "isMononym" = (if p.isMononym then some (.jbool true) else none) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields _ (encodePersonFields p) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem encodePerson_omits_givenName_when_none (p : Person) (hNone : p.givenName = none) :
    objField? (optFields (encodePersonFields p)) "givenName" = none := by
  have h := (personFields_lookup p).2.2.2.2.1
  simp [hNone] at h
  exact h

theorem decodeContributor_encodeContributor (c : Contributor) :
    decodeContributor (encodeContributor c) = .ok c := by
  cases c with
  | person p =>
    have ⟨hKeys, hKind, hSur, hIni, hGiven, hPart, hSuf, hRole, hStat, hMono⟩ := personFields_lookup p
    have hKindDec : reqCleanField (optFields (encodePersonFields p)) "kind" = .ok (CleanText.mkClean "person") := by
      simp [reqCleanField, hKind, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
    have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
    have hSurDec : reqCleanField (optFields (encodePersonFields p)) "surname" = .ok p.surname := by
      simp [reqCleanField, hSur, reqClean_of_clean]
    unfold decodeContributor encodeContributor
    simp only [reqObj, bind_ok, hKindDec, hPersonVal, hKeys, hSurDec,
      optCleanField_of_map _ "givenName" p.givenName hGiven,
      hIni, reqClean_of_clean,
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

theorem decodeContributor_person_omits_initials_with_givenName
    (surname givenName : CleanText) :
    decodeContributor (.jobj [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("givenName", .jstr givenName.val)
    ]) = .ok (.person { surname, initials := CleanText.empty, givenName := some givenName }) := by
  have hKind : reqCleanField [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("givenName", .jstr givenName.val)
    ] "kind" = .ok (CleanText.mkClean "person") := by
    simp [reqCleanField, objField?, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
  have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
  unfold decodeContributor
  simp only [reqObj, bind_ok, hKind, hPersonVal]
  simp [checkAllowedKeys, reqCleanField, optCleanField, optBoolField, objField?,
    reqClean_of_clean, bind_ok, map_ok]

theorem decodeContributor_person_null_initials_with_givenName
    (surname givenName : CleanText) :
    decodeContributor (.jobj [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("initials", .jnull),
      ("givenName", .jstr givenName.val)
    ]) = .ok (.person { surname, initials := CleanText.empty, givenName := some givenName }) := by
  have hKind : reqCleanField [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("initials", .jnull),
      ("givenName", .jstr givenName.val)
    ] "kind" = .ok (CleanText.mkClean "person") := by
    simp [reqCleanField, objField?, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
  have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
  unfold decodeContributor
  simp only [reqObj, bind_ok, hKind, hPersonVal]
  simp [checkAllowedKeys, reqCleanField, optCleanField, optBoolField, objField?,
    reqClean_of_clean, bind_ok, map_ok]

theorem decodeContributor_person_requires_initials_without_givenName
    (surname : CleanText) :
    decodeContributor (.jobj [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val)
    ]) = .error (.missingField "initials") := by
  have hKind : reqCleanField [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val)
    ] "kind" = .ok (CleanText.mkClean "person") := by
    simp [reqCleanField, objField?, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
  have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
  unfold decodeContributor
  simp only [reqObj, bind_ok, hKind, hPersonVal]
  simp [checkAllowedKeys, reqCleanField, optCleanField, objField?, reqClean_of_clean, bind_ok]
  rfl

theorem decodeContributor_person_null_initials_without_givenName
    (surname : CleanText) :
    decodeContributor (.jobj [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("initials", .jnull)
    ]) = .error (.missingField "initials") := by
  have hKind : reqCleanField [
      ("kind", .jstr "person"),
      ("surname", .jstr surname.val),
      ("initials", .jnull)
    ] "kind" = .ok (CleanText.mkClean "person") := by
    simp [reqCleanField, objField?, reqClean, reqStr, CleanText.ofString?, CleanText.ofChars?, CleanText.mkClean]; rfl
  have hPersonVal : (CleanText.mkClean "person").val = "person" := rfl
  unfold decodeContributor
  simp only [reqObj, bind_ok, hKind, hPersonVal]
  simp [checkAllowedKeys, reqCleanField, optCleanField, objField?, reqClean_of_clean, bind_ok]
  rfl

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

end CampCite.Export.Proofs
