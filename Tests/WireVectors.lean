import CampCite.Core
import CampCite.CTR13
import CampCite.APA7
import CampCite.HarvardAU
import CampCite.Export
import Tests.HardeningCore
import Tests.HardeningWire
import Tests.HardeningSections
import Tests.HardeningInText

namespace Tests.WireVectors

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def emptyDoc : CitationDocument :=
  { records := [], clusters := [] }

private def sampleDoc : CitationDocument :=
  { records :=
      [ { id := c "b1"
          ctrSection := .g01 .g1_1
          creators := [.person { surname := c "Patel", initials := c "R." }]
          date := .published { year := 2024 }
          title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "design")] }
          publisher := some (c "Harbour Press") },
        { id := c "j1"
          ctrSection := .g02 .g2_1
          creators := [.person { surname := c "Chen", initials := c "L." }]
          date := .published { year := 2024 }
          title := { tokens := [.plainWord (c "Wave"), .plainWord (c "models")] }
          containerTitle := some { text := c "Marine Review" }
          volume := some (c "9")
          issue := some (c "1")
          locator := some (.numericRange 10 22)
          doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.wave.2024") } ]
    clusters :=
      [ { id := c "cl1"
          mode := .parenthetical
          items := [{ recordId := c "b1", locator := some (.single 12) }] } ] }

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
      .ok { id := c "r", ctrSection := .g01 .g1_1 } := rfl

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
        [ { id := c "aj1"
            apaSection := .ch10_1_journal
            creators :=
              [.person { surname := c "Rivera", initials := c "A." },
               .person { surname := c "Lopez", initials := c "B." },
               .person { surname := c "Diaz", initials := c "C." }]
            date := .published { year := 2024, month := some 7, day := some 14, endDay := some 18 }
            title := { tokens := [.plainWord (c "Wave"), .plainWord (c "dynamics")] }
            containerTitle := some { text := c "Journal of Ocean Studies" }
            volume := some (c "12")
            issue := some (c "3")
            locator := some (.numericRange 10 20)
            doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jos.2024") } ]
      clusters :=
        [ { id := c "acl1"
            mode := .parenthetical
            items := [{ recordId := c "aj1", locator := some (.custom (c "Section 3")) }] } ] }
  match decodeStyleRequestJson defaultBounds (encodeAPADocumentJson apaDoc) with
  | .ok (.apa7 decoded) =>
    if decoded != apaDoc then
      throw <| IO.userError "WireVectors: APA7 JSON round-trip mismatch"
  | _ => throw <| IO.userError "WireVectors: APA7 JSON round-trip failed"
  let apaPlan := CampCite.APA7.planDocument apaDoc
  if apaPlan.verdict != .ready then
    throw <| IO.userError "WireVectors: APA7 expected ready verdict"
  let clRuns := (apaPlan.renderedClusters.head?.map (fun rc => rc.content)).getD []
  if clRuns != [StyledText.plainRun (c "(Rivera et al., 2024, Section 3)")] then
    throw <| IO.userError "WireVectors: APA7 et al. must be upright plain run"
  let bibRuns := (apaPlan.bibliography.head?.map (fun e => e.content)).getD []
  if !bibRuns.any (fun r => r.style == .italic && r.text == c "Journal of Ocean Studies") ||
     !bibRuns.any (fun r => r.style == .italic && r.text == c "12") ||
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
        [ { id := c "au_bk1"
            harvardSection := .unsw_book
            creators := [.person { surname := c "Harbour", initials := c "G." }]
            date := .published { year := 2021 }
            title := { tokens := [.plainWord (c "The"), .plainWord (c "Coast"), .punct (c ":"),
                                  .plainWord (c "Life"), .plainWord (c "in"), .properNoun (c "Sydney")] }
            edition := some (c "2nd ed.")
            publisher := some (c "Bayside Press")
            publisherPlace := some (c "Melbourne") },
          { id := c "au_prim"
            harvardSection := .unsw_book
            creators := [.person { surname := c "Gibbs", initials := c "G." }]
            date := .published { year := 1981 }
            title := { tokens := [.plainWord (c "Learning")] }
            secondaryOnly := true } ]
      clusters :=
        [ { id := c "au_cl1"
            mode := .parenthetical
            items := [{ recordId := c "au_prim",
                        primaryLocator := some (.single 39),
                        secondaryOf := some (c "au_bk1"),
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
  IO.println "Tests.WireVectors: PASS (7 kernel theorems + 16 runtime checks)"
  Tests.HardeningCore.runChecks
  Tests.HardeningWire.runChecks
  Tests.HardeningSections.runChecks
  Tests.HardeningInText.runChecks

end Tests.WireVectors

def main : IO Unit :=
  Tests.WireVectors.runChecks
