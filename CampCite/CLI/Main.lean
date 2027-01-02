import CampCite.CTR13.Plan
import CampCite.APA7.Plan
import CampCite.HarvardAU.Plan
import CampCite.IEEE.Plan
import CampCite.Vancouver.Plan
import CampCite.MLA9.Plan
import CampCite.Chicago18.Plan
import CampCite.Export.WireDispatch
import CampCite.CLI.ByteBudget

namespace CampCite.CLI

open CampCite.Core
open CampCite.Export

def cliVersion : String :=
  "camp-cite-lean 0.6.3 (CTR 13th + APA 7th + Harvard AU + IEEE + Vancouver + MLA 9th + Chicago 18th NB/AD kernel)"

private def readBoundedStdin (maxBytes : Nat) : IO (Except WireError String) := do
  let stdin ← IO.getStdin
  let chunkSize : USize := 16384
  let maxChunks := maxBytes / 16384 + 2
  let mut acc : ByteArray := ByteArray.empty
  let mut done := false
  for _ in [:maxChunks] do
    if done then break
    let buf ← stdin.read chunkSize
    if buf.isEmpty then
      done := true
    else
      acc := acc ++ buf
      if acc.size > maxBytes then
        return .error .inputTooLarge
  if acc.size > maxBytes then
    return .error .inputTooLarge
  match String.fromUTF8? acc with
  | some s => return .ok s
  | none => return .error (.invalidSyntax "stdin is not valid UTF-8")

def runCli (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println cliVersion
    return 0
  | ["--help"] | ["-h"] =>
    IO.println "Usage: camp-cite-cli [--version | --help]"
    IO.println "Reads a bounded CitationDocument/APADocument/HarvardAUDocument/IEEEDocument/VancouverDocument/MLADocument/Chicago18Document JSON object from stdin and prints DocumentPlan JSON."
    return 0
  | [] =>
    match ← readBoundedStdin defaultBounds.maxBytes with
    | .error err =>
      IO.eprintln (encodeWireErrorJson err)
      return 2
    | .ok raw =>
      match decodeStyleRequestJson defaultBounds raw with
      | .error err =>
        IO.eprintln (encodeWireErrorJson err)
        return 2
      | .ok req =>
        if exceedsEstimatedOutput req defaultBounds.maxBytes then
          IO.eprintln (encodeWireErrorJson .outputTooLarge)
          return 2
        else
          let plan := match req with
            | .ctr13 doc => CampCite.CTR13.planDocument doc
            | .apa7 doc => CampCite.APA7.planDocument doc
            | .harvardAU doc => CampCite.HarvardAU.planDocument doc
            | .ieee doc => CampCite.IEEE.planDocument doc
            | .vancouver doc => CampCite.Vancouver.planDocument doc
            | .mla9 doc => CampCite.MLA9.planDocument doc
            | .chicago18 doc => CampCite.Chicago18.planDocument doc
          let out := encodePlanJson plan
          if out.utf8ByteSize > 4 * defaultBounds.maxBytes then
            IO.eprintln (encodeWireErrorJson .outputTooLarge)
            return 2
          else
            IO.println out
            return 0
  | _ =>
    IO.eprintln (encodeWireErrorJson (.invalidSyntax "unsupported CLI arguments"))
    return 2

end CampCite.CLI

def main (args : List String) : IO UInt32 :=
  CampCite.CLI.runCli args
