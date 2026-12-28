import CampCite.CTR13
import CampCite.Export.Json
import CampCite.Export.JsonLeafProofs
import CampCite.Export.JsonProofs
import CampCite.Export.WireCore
import CampCite.Export.WireCodec
import CampCite.Export.WireNonInterference
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireProofs

namespace CampCite.Export

def verdictTag : CampCite.CTR13.SmokeVerdict -> String
  | .ready => "ready"
  | .needsInput => "needs_input"
  | .refused => "refused"

theorem verdictTag_ready : verdictTag .ready = "ready" := rfl

end CampCite.Export
