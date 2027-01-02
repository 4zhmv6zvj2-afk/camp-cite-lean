import CampCite.Core
import CampCite.CTR13
import CampCite.APA7
import CampCite.HarvardAU
import CampCite.IEEE
import CampCite.Export
import Tests.HardeningCore
import Tests.HardeningWire
import Tests.HardeningSections
import Tests.HardeningInText

namespace Tests.WireVectors

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

private def emptyDoc : CitationDocument :=
  { records := [], clusters := [] }

private def sampleDoc : CitationDocument :=
  { records :=
      [ { id := cleanLit "b1"
          ctrSection := .g01 .g1_1
          creators := [mkPerson "Patel" "R."]
          date := .published { year := 2024 }
          title := { tokens := [.plainWord (cleanLit "Coastal"), .plainWord (cleanLit "design")] }
          publisher := some (cleanLit "Harbour Press") },
        { id := cleanLit "j1"
          ctrSection := .g02 .g2_1
          creators := [mkPerson "Chen" "L."]
          date := .published { year := 2024 }
          title := { tokens := [.plainWord (cleanLit "Wave"), .plainWord (cleanLit "models")] }
          containerTitle := some { text := cleanLit "Marine Review" }
          volume := some (cleanLit "9")
          issue := some (cleanLit "1")
          locator := some (.numericRange 10 22)
          doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.wave.2024") } ]
    clusters :=
      [ { id := cleanLit "cl1"
          mode := .parenthetical
          items := [{ recordId := cleanLit "b1", locator := some (.single 12) }] } ] }

theorem wire_val_roundtrip_sampleDoc :
    decodeDocumentVal (encodeDocument sampleDoc) = .ok sampleDoc := rfl

theorem wire_json_parse_print_empty :
    parseJson defaultBounds (printJson (.jobj [("records", .jarr []), ("clusters", .jarr [])])) =
      .ok (.jobj [("records", .jarr []), ("clusters", .jarr [])]) := rfl

theorem wire_rejects_dup_key :
    decodeDocumentJson defaultBounds "{\"records\":[],\"records\":[]}" =
      .error (.duplicateKey "records") := rfl

theorem wire_rejects_unknown_top_field :
    decodeDocumentJson defaultBounds "{\"records\":[],\"extra\":true}" =
      .error (.unknownField "extra") := rfl

theorem wire_rejects_bidi_escape :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"x\\u202ey\",\"section\":\"G1.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem wire_rejects_trailing_dot_doi :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"doi\":\"https://doi.org/10.5555/x.\"}]}" =
      .error (.invalidUrl "doi") := rfl

theorem wire_ignores_publisher_place_val :
    decodeRecord (.jobj [("id", .jstr "r"), ("section", .jstr "G1.1"), ("publisherPlace", .jstr "London")]) =
      .ok { id := cleanLit "r", ctrSection := .g01 .g1_1 } := rfl

def runChecks : IO Unit := do
  -- Full JSON string round-trip on multi-record document
  let encoded := encodeDocumentJson sampleDoc
  match decodeDocumentJson defaultBounds encoded with
  | .ok decoded =>
    if decoded != sampleDoc then
      throw <| IO.userError "WireVectors: round-trip mismatch on sampleDoc"
  | .error e =>
    throw <| IO.userError s!"WireVectors: unexpected decode error: {wireErrorCode e}"
  -- Empty document JSON round-trip
  match decodeDocumentJson defaultBounds (encodeDocumentJson emptyDoc) with
  | .ok decoded =>
    if decoded != emptyDoc then
      throw <| IO.userError "WireVectors: round-trip mismatch on emptyDoc"
  | .error e =>
    throw <| IO.userError s!"WireVectors: emptyDoc decode error: {wireErrorCode e}"
  -- Publisher place non-interference at JSON string level
  let withPlace := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"publisher\":\"Press\",\"publisherPlace\":\"London\"}]}"
  let withoutPlace := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"publisher\":\"Press\"}]}"
  match decodeDocumentJson defaultBounds withPlace, decodeDocumentJson defaultBounds withoutPlace with
  | .ok d1, .ok d2 =>
    if d1 != d2 then
      throw <| IO.userError "WireVectors: publisherPlace affected decoded document"
  | _, _ =>
    throw <| IO.userError "WireVectors: publisherPlace test failed to decode"
  -- Plan ready check
  let plan := planDocument sampleDoc
  if plan.verdict != .ready then
    throw <| IO.userError "WireVectors: expected ready verdict"
  -- Depth limit rejection
  let big := String.ofList (List.replicate 64 '[')
  match parseJson { defaultBounds with maxDepth := 16 } big with
  | .error .depthExceeded => pure ()
  | _ => throw <| IO.userError "WireVectors: expected depthExceeded for deep nesting"
  let rawCtrExplicit := "{\"schemaVersion\":1,\"style\":\"harvard_ctr\",\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"publisher\":\"Press\"}]}"
  let rawCtrOmitted := "{\"schemaVersion\":1,\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"publisher\":\"Press\"}]}"
  match decodeStyleRequestJson defaultBounds rawCtrExplicit, decodeStyleRequestJson defaultBounds rawCtrOmitted with
  | .ok (.ctr13 d1), .ok (.ctr13 d2) =>
    if d1 != d2 then
      throw <| IO.userError "WireVectors: explicit harvard_ctr diverged from omitted style"
  | _, _ =>
    throw <| IO.userError "WireVectors: harvard_ctr dispatch failed"
  let apaDoc : CampCite.APA7.APADocument :=
    { records :=
        [ { id := cleanLit "aj1"
            apaSection := .ch10_1_journal
            creators :=
              [mkPerson "Rivera" "A.",
               mkPerson "Lopez" "B.",
               mkPerson "Diaz" "C."]
            date := .published { year := 2024, month := some 7, day := some 14, endDay := some 18 }
            title := { tokens := [.plainWord (cleanLit "Wave"), .plainWord (cleanLit "dynamics")] }
            containerTitle := some { text := cleanLit "Journal of Ocean Studies" }
            volume := some (cleanLit "12")
            issue := some (cleanLit "3")
            locator := some (.numericRange 10 20)
            doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jos.2024") } ]
      clusters :=
        [ { id := cleanLit "acl1"
            mode := .parenthetical
            items := [{ recordId := cleanLit "aj1", locator := some (.custom (cleanLit "Section 3")) }] } ] }
  match decodeStyleRequestJson defaultBounds (encodeAPADocumentJson apaDoc) with
  | .ok (.apa7 decoded) =>
    if decoded != apaDoc then
      throw <| IO.userError "WireVectors: APA7 JSON round-trip mismatch"
  | _ => throw <| IO.userError "WireVectors: APA7 JSON round-trip failed"
  let apaPlan := CampCite.APA7.planDocument apaDoc
  if apaPlan.verdict != .ready then
    throw <| IO.userError "WireVectors: APA7 expected ready verdict"
  let clRuns := (apaPlan.renderedClusters.head?.map (fun rc => rc.content)).getD []
  if clRuns != [StyledText.plainRun (cleanLit "(Rivera et al., 2024, Section 3)")] then
    throw <| IO.userError "WireVectors: APA7 et al. must be upright plain run"
  let bibRuns := (apaPlan.bibliography.head?.map (fun e => e.content)).getD []
  if !bibRuns.any (fun r => r.style == .italic && r.text == cleanLit "Journal of Ocean Studies") ||
     !bibRuns.any (fun r => r.style == .italic && r.text == cleanLit "12") ||
     !bibRuns.any (fun r => r.style == .plain && r.text.val == "(3), 10–20. https://doi.org/10.5555/example.jos.2024") then
    throw <| IO.userError "WireVectors: APA7 journal italic/plain run check failed"
  if ({ year := 2024, month := some 6, day := some 30, endMonth := some 7, endDay := some 2 } : PartialDate).isValid != true ||
     ({ year := 2024, month := some 7, day := some 18, endDay := some 14 } : PartialDate).isValid != false ||
     ({ year := 2024, endMonth := some 5 } : PartialDate).isValid != false then
    throw <| IO.userError "WireVectors: PartialDate endMonth/endDay validation failed"
  let bigWord := String.ofList (List.replicate 4200 'a')
  let rawOverTitle := "{\"style\":\"apa7\",\"records\":[{\"id\":\"r1\",\"section\":\"10.1\",\"title\":[{\"kind\":\"plainWord\",\"text\":\"" ++ bigWord ++ "\"}]}]}"
  match decodeStyleRequestJson defaultBounds rawOverTitle with
  | .error .stringTooLong => pure ()
  | _ => throw <| IO.userError "WireVectors: APA7 expected stringTooLong on overlong title"
  let auDoc : CampCite.HarvardAU.HarvardAUDocument :=
    { records :=
        [ { id := cleanLit "au_bk1"
            harvardSection := .unsw_book
            creators := [mkPerson "Harbour" "G."]
            date := .published { year := 2021 }
            title := { tokens := [.plainWord (cleanLit "The"), .plainWord (cleanLit "Coast"), .punct (cleanLit ":"),
                                  .plainWord (cleanLit "Life"), .plainWord (cleanLit "in"), .properNoun (cleanLit "Sydney")] }
            edition := some (cleanLit "2nd ed.")
            publisher := some (cleanLit "Bayside Press")
            publisherPlace := some (cleanLit "Melbourne") },
          { id := cleanLit "au_prim"
            harvardSection := .unsw_book
            creators := [mkPerson "Gibbs" "G."]
            date := .published { year := 1981 }
            title := { tokens := [.plainWord (cleanLit "Learning")] }
            secondaryOnly := true } ]
      clusters :=
        [ { id := cleanLit "au_cl1"
            mode := .parenthetical
            items := [{ recordId := cleanLit "au_prim",
                        primaryLocator := some (.single 39),
                        secondaryOf := some (cleanLit "au_bk1"),
                        locator := some (.single 12) }] } ] }
  match decodeStyleRequestJson defaultBounds (encodeHarvardAUDocumentJson auDoc) with
  | .ok (.harvardAU decoded) =>
    if decoded != auDoc then
      throw <| IO.userError "WireVectors: HarvardAU JSON round-trip mismatch"
  | _ => throw <| IO.userError "WireVectors: HarvardAU JSON round-trip failed"
  let auPlan := CampCite.HarvardAU.planDocument auDoc
  if auPlan.verdict != .ready then
    throw <| IO.userError "WireVectors: HarvardAU expected ready verdict"
  let auCl := (auPlan.renderedClusters.head?.map (fun rc => rc.content.plainText)).getD ""
  if auCl != "(Gibbs 1981, p. 39, cited in Harbour 2021, p. 12)" then
    throw <| IO.userError s!"WireVectors: HarvardAU secondary cluster mismatch: {auCl}"
  let auBib := (auPlan.bibliography.head?.map (fun e => e.content.plainText)).getD ""
  if auBib != "Harbour, G 2021, The coast: life in Sydney, 2nd edn, Bayside Press, Melbourne." then
    throw <| IO.userError s!"WireVectors: HarvardAU book bibliography mismatch: {auBib}"
  let ieeeDoc : CampCite.IEEE.IEEEDocument :=
    { records :=
        [ { id := cleanLit "ie_p1"
            ieeeSection := .secII_M_periodical
            creators :=
              [ { surname := cleanLit "Pratt", initials := cleanLit "W.P.", suffix := some (cleanLit "Jr.") },
                { surname := cleanLit "Etten", initials := cleanLit "J.", particle := some (cleanLit "van") },
                { surname := cleanLit "Nolan", initials := cleanLit "E." } ].map Contributor.person
            date := .published { year := 2024, month := some 7, endMonth := some 8 }
            title := { tokens := [.plainWord (cleanLit "Signal"), .plainWord (cleanLit "filters"), .punct (cleanLit ":"),
                                  .plainWord (cleanLit "An"), .plainWord (cleanLit "adaptive"), .plainWord (cleanLit "design")] }
            containerTitle := some { text := cleanLit "IEEE Trans. Signal Process." }
            volume := some (cleanLit "72")
            issue := some (cleanLit "4")
            articleNumber := some (cleanLit "980142")
            doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.tsp.2024") },
          { id := cleanLit "ie_b1"
            ieeeSection := .secII_B_book
            creators := [mkPerson "Sato" "K.", mkPerson "Lin" "M."]
            date := .published { year := 2023 }
            title := { tokens := [.plainWord (cleanLit "Optical"), .plainWord (cleanLit "waveguides")] }
            edition := some (cleanLit "2nd ed.")
            publisherPlace := some (cleanLit "Boston, MA, USA")
            publisher := some (cleanLit "Harbour Press") } ]
      clusters :=
        [ { id := cleanLit "ie_c1"
            mode := .narrative
            items := [{ recordId := cleanLit "ie_b1" }] },
          { id := cleanLit "ie_c2"
            mode := .parenthetical
            items := [{ recordId := cleanLit "ie_p1", locator := some (.custom (cleanLit "Thm. 1")) },
                      { recordId := cleanLit "ie_b1", locator := some (.numericRange 5 10) }] } ] }
  match decodeStyleRequestJson defaultBounds (encodeIEEEDocumentJson ieeeDoc) with
  | .ok (.ieee decoded) =>
    if decoded != ieeeDoc then
      throw <| IO.userError "WireVectors: IEEE JSON round-trip mismatch"
  | _ => throw <| IO.userError "WireVectors: IEEE JSON round-trip failed"
  let ieeePlan := CampCite.IEEE.planDocument ieeeDoc
  if ieeePlan.verdict != .ready then
    throw <| IO.userError "WireVectors: IEEE expected ready verdict"
  let ieCl1 := (ieeePlan.renderedClusters.head?.map (fun rc => rc.content.plainText)).getD ""
  if ieCl1 != "Sato and Lin [1]" then
    throw <| IO.userError s!"WireVectors: IEEE narrative cluster mismatch: {ieCl1}"
  let ieCl2 := ((ieeePlan.renderedClusters.drop 1).head?.map (fun rc => rc.content.plainText)).getD ""
  if ieCl2 != "[1, pp. 5–10], [2, Thm. 1]" then
    throw <| IO.userError s!"WireVectors: IEEE sorted cluster mismatch: {ieCl2}"
  let ieBib1 := (ieeePlan.bibliography.head?.map (fun e => e.content.plainText)).getD ""
  if ieBib1 != "[1] K. Sato and M. Lin, Optical Waveguides, 2nd ed. Boston, MA, USA: Harbour Press, 2023." then
    throw <| IO.userError s!"WireVectors: IEEE book bibliography mismatch: {ieBib1}"
  let ieBib2 := ((ieeePlan.bibliography.drop 1).head?.map (fun e => e.content.plainText)).getD ""
  if ieBib2 != "[2] W. P. Pratt Jr., J. van Etten, and E. Nolan, \"Signal filters: An adaptive design,\" IEEE Trans. Signal Process., vol. 72, no. 4, Jul./Aug. 2024, Art. no. 980142, doi: 10.5555/example.tsp.2024." then
    throw <| IO.userError s!"WireVectors: IEEE periodical bibliography mismatch: {ieBib2}"
  IO.println "Tests.WireVectors: PASS (7 kernel theorems + 22 runtime checks)"
  Tests.HardeningCore.runChecks
  Tests.HardeningWire.runChecks
  Tests.HardeningSections.runChecks
  Tests.HardeningInText.runChecks

end Tests.WireVectors

def main : IO Unit :=
  Tests.WireVectors.runChecks
