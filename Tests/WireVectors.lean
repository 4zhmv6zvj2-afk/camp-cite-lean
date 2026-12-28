import CampCite.Core
import CampCite.CTR13
import CampCite.Export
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
  IO.println "Tests.WireVectors: PASS (7 kernel theorems + 5 runtime checks)"
  Tests.HardeningWire.runChecks
  Tests.HardeningSections.runChecks
  Tests.HardeningInText.runChecks

end Tests.WireVectors

def main : IO Unit :=
  Tests.WireVectors.runChecks
