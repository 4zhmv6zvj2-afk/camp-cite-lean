import CampCite.Export.WireCoreProofs

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.Export
open CampCite.Export.WireCore

private theorem citationItemFields_lookup (item : CitationItem) :
    let kvs := optFields (encodeCitationItemFields item)
    checkAllowedKeys ["recordId", "prefixText", "suffixText", "locator", "primaryLocator", "suppressAuthor", "suppressDate", "secondaryOf"] kvs = .ok () ∧
    objField? kvs "recordId" = some (.jstr item.recordId.val) ∧
    objField? kvs "prefixText" = item.prefixText.map (fun t => .jstr t.val) ∧
    objField? kvs "suffixText" = item.suffixText.map (fun t => .jstr t.val) ∧
    objField? kvs "locator" = item.locator.map encodeLocator ∧
    objField? kvs "primaryLocator" = item.primaryLocator.map encodeLocator ∧
    objField? kvs "suppressAuthor" = (if item.suppressAuthor then some (.jbool true) else none) ∧
    objField? kvs "suppressDate" = (if item.suppressDate then some (.jbool true) else none) ∧
    objField? kvs "secondaryOf" = item.secondaryOf.map (fun t => .jstr t.val) := by
  dsimp only
  refine ⟨checkAllowedKeys_optFields _ (encodeCitationItemFields item) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (unfold encodeCitationItemFields
     repeat (rw [objField?_optFields_ne _ _ _ _ rfl])
     exact objField?_optFields_eq _ _ _ rfl)

theorem decodeCitationItem_encodeCitationItem (item : CitationItem) :
    decodeCitationItem (encodeCitationItem item) = .ok item := by
  have ⟨hKeys, hId, hPre, hSuf, hLoc, hPLoc, hSup, hSupDate, hSec⟩ := citationItemFields_lookup item
  have hIdDec : reqCleanField (optFields (encodeCitationItemFields item)) "recordId" = .ok item.recordId := by
    simp [reqCleanField, hId, reqClean_of_clean]
  unfold decodeCitationItem encodeCitationItem
  simp only [reqObj, bind_ok, hKeys, hIdDec,
    optCleanField_of_map _ "prefixText" item.prefixText hPre,
    optCleanField_of_map _ "suffixText" item.suffixText hSuf,
    optLocatorField_of_map_key _ "locator" item.locator hLoc,
    optLocatorField_of_map_key _ "primaryLocator" item.primaryLocator hPLoc,
    optBoolField_of_ite _ "suppressAuthor" item.suppressAuthor hSup,
    optBoolField_of_ite _ "suppressDate" item.suppressDate hSupDate,
    optCleanField_of_map _ "secondaryOf" item.secondaryOf hSec]

theorem decodeCluster_encodeCluster (c : CitationCluster) :
    decodeCluster (encodeCluster c) = .ok c := by
  rcases c with ⟨cid, mode, items⟩
  have hItems :=
    decodeList_map_ok "items" encodeCitationItem decodeCitationItem
      decodeCitationItem_encodeCitationItem items
  simp [encodeCluster, decodeCluster, reqObj, reqCleanField, objField?,
    checkAllowedKeys, reqClean_of_clean, decodeClusterMode_encodeClusterMode, hItems, bind_ok]

end CampCite.Export.Proofs
