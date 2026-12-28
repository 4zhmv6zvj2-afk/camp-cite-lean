import CampCite.CTR13.Plan
import CampCite.APA7.Plan
import CampCite.Export.WireDispatch

namespace CampCite.CLI

open CampCite.Core
open CampCite.Export

def cliVersion : String :=
  "camp-cite-lean 0.2.0 (CTR 13th + APA 7th kernel)"

private def contributorsCharLen (cs : List Contributor) : Nat :=
  cs.foldl (fun acc c => acc + match c with
    | .person p => p.surname.chars.length + p.initials.chars.length +
        (p.particle.map (fun t => t.chars.length)).getD 0 +
        (p.suffix.map (fun t => t.chars.length)).getD 0 + 8
    | .organisation o => o.name.chars.length +
        (o.shortName.map (fun t => t.chars.length)).getD 0 + 8) 0

private def ctrRecordInTextChars (r : CampCite.CTR13.CTRRecord) : Nat :=
  let creatorLen := contributorsCharLen r.creators
  let titleLen := WireCore.workTitleCharCount r.title
  let contLen := (r.containerTitle.map (fun c => c.text.chars.length)).getD 0
  let urlLen := (r.url.map (fun u => u.raw.chars.length)).getD 0
  let doiLen := (r.doi.map (fun d => d.raw.chars.length)).getD 0
  max creatorLen (max titleLen (max contLen (max urlLen doiLen))) + 64

private def apaRecordInTextChars (r : CampCite.APA7.APARecord) : Nat :=
  let creatorLen := contributorsCharLen r.creators
  let otherLen := contributorsCharLen r.otherContributors
  let editorLen := contributorsCharLen r.editors
  let pubLen := (r.publisher.map (fun t => t.chars.length)).getD 0
  let handleLen := (r.handle.map (fun t => t.chars.length)).getD 0
  let legalLen := (r.legalCitation.map (fun t => t.chars.length)).getD 0
  let titleLen := WireCore.workTitleCharCount r.title
  let shortLen := (r.shortTitle.map WireCore.workTitleCharCount).getD 0
  let urlLen := (r.url.map (fun u => u.raw.chars.length)).getD 0
  let doiLen := (r.doi.map (fun d => d.raw.chars.length)).getD 0
  let genreLen := (r.genre.map (fun t => t.chars.length)).getD 0
  let authMax := max (max creatorLen otherLen) (max editorLen (max pubLen handleLen))
  let workMax := max (max titleLen shortLen) (max legalLen (max urlLen doiLen))
  max authMax workMax + genreLen + 64

private def itemExtraChars (it : CitationItem) : Nat :=
  (it.prefixText.map (fun t => t.chars.length)).getD 0 +
  (it.suffixText.map (fun t => t.chars.length)).getD 0 +
  (it.locator.map (fun l => l.renderInText.chars.length)).getD 0 + 32

private def dedupMaxWeight : List (RecordId × Nat) → List (RecordId × Nat)
  | [] => []
  | [p] => [p]
  | (k1, w1) :: (k2, w2) :: rest =>
    if k1 == k2 then dedupMaxWeight ((k1, max w1 w2) :: rest)
    else (k1, w1) :: dedupMaxWeight ((k2, w2) :: rest)

private def exceedsEstimatedOutputPairs (pairs : List (RecordId × Nat))
    (clusters : List CitationCluster) (maxEstPlain : Nat) : Bool :=
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  let tree := bstOfSorted (dedupMaxWeight sorted)
  let weightOf (rid : RecordId) : Nat :=
    match bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid tree with
    | some (_, w) => w
    | none => 64
  let totalEst := clusters.foldl (fun acc c =>
    c.items.foldl (fun acc2 it =>
      let secW := match it.secondaryOf with
        | some sid => weightOf sid
        | none => 0
      acc2 + weightOf it.recordId + secW + itemExtraChars it) acc) 0
  totalEst > maxEstPlain

private def exceedsEstimatedOutput (req : StyleRequest) (maxEstPlain : Nat) : Bool :=
  match req with
  | .ctr13 doc =>
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ctrRecordInTextChars r))
      doc.clusters maxEstPlain
  | .apa7 doc =>
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, apaRecordInTextChars r))
      doc.clusters maxEstPlain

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
    IO.println "Reads a bounded CitationDocument/APADocument JSON object from stdin and prints DocumentPlan JSON."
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
        if exceedsEstimatedOutput req (defaultBounds.maxBytes / 2) then
          IO.eprintln (encodeWireErrorJson .outputTooLarge)
          return 2
        else
          let plan := match req with
            | .ctr13 doc => CampCite.CTR13.planDocument doc
            | .apa7 doc => CampCite.APA7.planDocument doc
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
