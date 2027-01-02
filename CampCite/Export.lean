import CampCite.CTR13
import CampCite.APA7
import CampCite.HarvardAU
import CampCite.IEEE
import CampCite.Vancouver
import CampCite.MLA9
import CampCite.Chicago18
import CampCite.Export.Json
import CampCite.Export.JsonLeafProofs
import CampCite.Export.JsonProofs
import CampCite.Export.WireCore
import CampCite.Export.WirePlan
import CampCite.Export.WireCodec
import CampCite.Export.WireCodecAPA7
import CampCite.Export.WireCodecHarvardAU
import CampCite.Export.WireCodecIEEE
import CampCite.Export.WireCodecVancouver
import CampCite.Export.WireCodecMLA9
import CampCite.Export.WireCodecChicago18
import CampCite.Export.WireDispatch
import CampCite.Export.WireNonInterference
import CampCite.Export.WireCoreProofs
import CampCite.Export.WireCoreContributorProofs
import CampCite.Export.WireCoreItemProofs
import CampCite.Export.WirePlanProofs
import CampCite.Export.WireProofs
import CampCite.Export.WireAPA7Proofs
import CampCite.Export.WireHarvardAUProofs
import CampCite.Export.WireIEEEProofs
import CampCite.Export.WireVancouverProofs
import CampCite.Export.WireMLA9Proofs
import CampCite.Export.WireChicago18Proofs

namespace CampCite.Export

def verdictTag : CampCite.CTR13.SmokeVerdict -> String
  | .ready => "ready"
  | .needsInput => "needs_input"
  | .refused => "refused"

theorem verdictTag_ready : verdictTag .ready = "ready" := rfl

end CampCite.Export
