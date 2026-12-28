import CampCite.Core
import CampCite.CTR13
import CampCite.Export

theorem smoke_roundtrip_ready :
    CampCite.Export.verdictTag (CampCite.CTR13.classifySmoke "ok") = "ready" := by
  decide

def main : IO Unit := do
  let v := CampCite.CTR13.classifySmoke "ok"
  if CampCite.Export.verdictTag v != "ready" then
    throw <| IO.userError "Stage 0 smoke check failed for clean input"
  let bad := CampCite.CTR13.classifySmoke (String.singleton (Char.ofNat 0x202E))
  if CampCite.Export.verdictTag bad != "refused" then
    throw <| IO.userError "Stage 0 smoke check failed for BiDi control input"
  IO.println "Tests.Smoke: PASS (2/2 checks)"
