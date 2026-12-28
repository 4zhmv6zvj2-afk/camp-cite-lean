import CampCite.CTR13.Plan
import CampCite.Export.WireCodec

namespace CampCite.CLI

open CampCite.CTR13
open CampCite.Export

def cliVersion : String :=
  "camp-cite-lean 0.1.0 (Stage 1 CTR 13th kernel)"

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
    IO.println "Reads a bounded CitationDocument JSON object from stdin and prints DocumentPlan JSON."
    return 0
  | [] =>
    match ← readBoundedStdin defaultBounds.maxBytes with
    | .error err =>
      IO.eprintln (encodeWireErrorJson err)
      return 2
    | .ok raw =>
      match decodeDocumentJson defaultBounds raw with
      | .error err =>
        IO.eprintln (encodeWireErrorJson err)
        return 2
      | .ok doc =>
        let plan := planDocument doc
        IO.println (encodePlanJson plan)
        return 0
  | _ =>
    IO.eprintln (encodeWireErrorJson (.invalidSyntax "unsupported CLI arguments"))
    return 2

end CampCite.CLI

def main (args : List String) : IO UInt32 :=
  CampCite.CLI.runCli args
