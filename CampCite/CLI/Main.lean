import CampCite.CTR13.Plan
import CampCite.APA7.Plan
import CampCite.Export.WireDispatch

namespace CampCite.CLI

open CampCite.Core
open CampCite.Export

def cliVersion : String :=
  "camp-cite-lean 0.2.0 (CTR 13th + APA 7th kernel)"

private def estJsonCharBytes (c : Char) : Nat :=
  let n := c.toNat
  if c == '"' || c == '\\' then 2
  else if n <= 0x7F then 1
  else if n <= 0x7FF then 2
  else if n <= 0xFFFF then 3
  else 4

private def estJsonTextBytes (t : CleanText) : Nat :=
  t.chars.foldl (fun acc c => acc + estJsonCharBytes c) 0

private def estOptTextBytes (ot : Option CleanText) : Nat :=
  (ot.map estJsonTextBytes).getD 0

private def estWorkTitleJsonBytes (wt : WorkTitle) : Nat :=
  let body := wt.tokens.foldl (fun acc tok =>
    acc + match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t =>
        estJsonTextBytes t) 0
  body + wt.tokens.length

private def isEmojiBaseChar (c : Char) : Bool :=
  let n := c.toNat
  (0x1F300 <= n && n <= 0x1FAFF) ||
  (0x2600 <= n && n <= 0x27BF) ||
  (0x2300 <= n && n <= 0x23FF) ||
  (0x2B05 <= n && n <= 0x2B55) ||
  (0x1F1E6 <= n && n <= 0x1F1FF)

private def isEmojiModChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0xFE0F || n == 0x20E3 || (0x1F3FB <= n && n <= 0x1F3FF) || n == 0x200D

private def estEmojiSplitsChars (initInEmoji hasPrev : Bool) (cs : List Char) :
    Bool × Bool × Nat :=
  cs.foldl (fun (inEm, prev, splits) c =>
    let curEm := isEmojiBaseChar c || (inEm && isEmojiModChar c)
    let splits' := if prev && curEm != inEm then splits + 1 else splits
    (curEm, true, splits')) (initInEmoji, hasPrev, 0)

private def estWorkTitleEmojiSplitBytes (wt : WorkTitle) : Nat :=
  let (_, _, splits) := wt.tokens.foldl (fun (inEm, hasPrev, acc) tok =>
    let chars := match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t => t.chars
    let (inEm', hasPrev', d) := estEmojiSplitsChars inEm hasPrev chars
    (inEm', hasPrev', acc + d)) (false, false, 0)
  (splits + 1) * 32

private def contributorsJsonBytes (cs : List Contributor) : Nat :=
  cs.foldl (fun acc c => acc + match c with
    | .person p =>
      estJsonTextBytes p.surname + estJsonTextBytes p.initials +
      estOptTextBytes p.particle + estOptTextBytes p.suffix + 12
    | .organisation o =>
      estJsonTextBytes o.name + estOptTextBytes o.shortName +
      estOptTextBytes o.parentName + 12) 0

private def ctrRecordInTextJsonBytes (r : CampCite.CTR13.CTRRecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let titleLen := estWorkTitleJsonBytes r.title
  let contLen := (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0
  let urlLen := (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  2 * max creatorLen (max titleLen (max contLen (max urlLen doiLen))) + 128

private def ctrRecordBibJsonBytes (r : CampCite.CTR13.CTRRecord) : Nat :=
  let body :=
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    estWorkTitleJsonBytes r.title + estOptTextBytes r.translatedTitle +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.edition + estOptTextBytes r.volume + estOptTextBytes r.issue +
    estOptTextBytes r.series + estOptTextBytes r.identifier + estOptTextBytes r.publisher +
    estOptTextBytes r.translator + estOptTextBytes r.originalLanguage +
    estOptTextBytes r.narrator + estOptTextBytes r.illustrator +
    estOptTextBytes r.reprintNote + estOptTextBytes r.formatTag +
    estOptTextBytes r.medium + estOptTextBytes r.recipient +
    estOptTextBytes r.jurisdiction + estOptTextBytes r.description +
    estOptTextBytes r.venue + estOptTextBytes r.eventDate +
    estOptTextBytes r.collectionName +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0 +
    (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  2 * body + 192

private def apaRecordInTextJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let otherLen := contributorsJsonBytes r.otherContributors
  let editorLen := contributorsJsonBytes r.editors
  let pubLen := estOptTextBytes r.publisher
  let handleLen := estOptTextBytes r.handle
  let legalLen := estOptTextBytes r.legalCitation
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let urlLen := (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  let genreLen := estOptTextBytes r.genre
  let authMax := max (max creatorLen otherLen) (max editorLen (max pubLen handleLen))
  let workMax := max (max titleLen shortLen) (max legalLen (max urlLen doiLen))
  2 * (max authMax workMax + genreLen) + 128

private def apaRecordBibJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
  let descLen := r.descriptors.foldl (fun acc t => acc + estJsonTextBytes t + 2) 0
  let body :=
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    contributorsJsonBytes r.translators + contributorsJsonBytes r.otherContributors +
    estWorkTitleJsonBytes r.title +
    (r.originalTitle.map estWorkTitleJsonBytes).getD 0 +
    estOptTextBytes r.translatedTitle +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.volumeTitle + estOptTextBytes r.collectionTitle +
    estOptTextBytes r.publisher + estOptTextBytes r.institution +
    estOptTextBytes r.archive + estOptTextBytes r.archiveId +
    estOptTextBytes r.reportNumber + estOptTextBytes r.version +
    estOptTextBytes r.genre + descLen + estOptTextBytes r.handle +
    estOptTextBytes r.conferenceName + estOptTextBytes r.conferenceLocation +
    estOptTextBytes r.jurisdiction + estOptTextBytes r.legalCitation +
    estOptTextBytes r.court + estOptTextBytes r.arxivId +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0 +
    (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  let emojiOverhead :=
    match r.apaSection with
    | .ch10_15_social => estWorkTitleEmojiSplitBytes r.title
    | _ => 0
  2 * body + emojiOverhead + 192

private def itemExtraJsonBytes (it : CitationItem) : Nat :=
  let body :=
    estOptTextBytes it.prefixText +
    estOptTextBytes it.suffixText +
    (it.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0
  2 * body + 96

private def dedupMaxWeight : List (RecordId × Nat) → List (RecordId × Nat)
  | [] => []
  | [p] => [p]
  | (k1, w1) :: (k2, w2) :: rest =>
    if k1 == k2 then dedupMaxWeight ((k1, max w1 w2) :: rest)
    else (k1, w1) :: dedupMaxWeight ((k2, w2) :: rest)

private def unknownIdJsonBytes (rid : RecordId) : Nat :=
  3 * estJsonTextBytes rid + 128

private def exceedsEstimatedOutputPairs (pairs : List (RecordId × Nat)) (bibBytes : Nat)
    (clusters : List CitationCluster) (maxEstBytes : Nat) : Bool :=
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  let tree := bstOfSorted (dedupMaxWeight sorted)
  let weightOf (rid : RecordId) : Nat :=
    match bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid tree with
    | some (_, w) => w
    | none => unknownIdJsonBytes rid
  let totalEst := clusters.foldl (fun acc c =>
    c.items.foldl (fun acc2 it =>
      let secW := match it.secondaryOf with
        | some sid => weightOf sid
        | none => 0
      acc2 + weightOf it.recordId + secW + itemExtraJsonBytes it) acc) bibBytes
  totalEst > maxEstBytes

private def exceedsEstimatedOutput (req : StyleRequest) (maxEstBytes : Nat) : Bool :=
  match req with
  | .ctr13 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + ctrRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ctrRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .apa7 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + apaRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, apaRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes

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
        if exceedsEstimatedOutput req (2 * defaultBounds.maxBytes) then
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
