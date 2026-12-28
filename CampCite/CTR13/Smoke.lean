import CampCite.Core

namespace CampCite.CTR13

/-- Stage 0 smoke verdict mirroring the planned `DocumentPlan.verdict` type. -/
inductive SmokeVerdict where
  | ready
  | needsInput
  | refused
  deriving DecidableEq, Repr

def classifySmoke (text : String) : SmokeVerdict :=
  if CampCite.Core.isCleanString text then .ready else .refused

theorem classifySmoke_empty : classifySmoke "" = .ready := rfl

theorem classifySmoke_clean_sound (s : String) (h : CampCite.Core.isCleanString s = true) :
    classifySmoke s = .ready := by
  simp [classifySmoke, h]

theorem classifySmoke_dirty_refused (s : String) (h : CampCite.Core.isCleanString s = false) :
    classifySmoke s = .refused := by
  simp [classifySmoke, h]

end CampCite.CTR13
