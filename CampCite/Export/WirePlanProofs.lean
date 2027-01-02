import CampCite.Export.WirePlan

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.Export
open CampCite.Export.WireCore

theorem encodePlan_omits_notes_when_empty (p : DocumentPlan) (hEmpty : p.notes = []) :
    ∃ kvs, encodePlan p = .jobj kvs ∧
      kvs.map Prod.fst = ["verdict", "renderedClusters", "bibliography", "diagnostics"] ∧
      objField? kvs "notes" = none := by
  refine ⟨encodePlanFields p, rfl, ?_, ?_⟩
  . simp [encodePlanFields, hEmpty]
  . simp [encodePlanFields, hEmpty, objField?]

theorem encodePlan_includes_notes_when_nonempty (p : DocumentPlan) (hNonEmpty : p.notes ≠ []) :
    ∃ kvs, encodePlan p = .jobj kvs ∧
      kvs.map Prod.fst = ["verdict", "renderedClusters", "bibliography", "diagnostics", "notes"] ∧
      objField? kvs "notes" = some (.jarr (p.notes.map fun n =>
        .jobj [
          ("number", .jnat n.number),
          ("clusterId", .jstr n.clusterId.val),
          ("runs", encodeStyledText n.content),
          ("plain", .jstr n.content.plainText)
        ])) := by
  cases h : p.notes with
  | nil => exact absurd h hNonEmpty
  | cons n rest =>
    refine ⟨encodePlanFields p, rfl, ?_, ?_⟩
    . simp [encodePlanFields, h]
    . simp [encodePlanFields, encodeRenderedNote, h, objField?]

end CampCite.Export.Proofs
