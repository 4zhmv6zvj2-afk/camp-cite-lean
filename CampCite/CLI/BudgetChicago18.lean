import CampCite.Chicago18.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core
open CampCite.Chicago18

private def chicago18RecordBodyBytes (r : Chicago18Record) : Nat :=
  let unsupLen := match r.chicagoSection with
    | .explicitlyUnsupported sid => estJsonTextBytes sid
    | _ => 0
  unsupLen +
  contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
  contributorsJsonBytes r.translators + contributorsJsonBytes r.reviewedAuthor +
  estCustomRolesJsonBytes r.creators + estCustomRolesJsonBytes r.editors +
  estCustomRolesJsonBytes r.translators + estCustomRolesJsonBytes r.reviewedAuthor +
  estSeasonJsonBytes r.date +
  estOptPartialDateSeasonBytes r.originalDate +
  estOptPartialDateSeasonBytes r.accessedDate +
  estOptPartialDateSeasonBytes r.conferenceDate +
  estWorkTitleJsonBytes r.title +
  (r.shortTitle.map estWorkTitleJsonBytes).getD 0 +
  (r.reviewedWorkTitle.map estWorkTitleJsonBytes).getD 0 +
  (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
  estOptTextBytes r.edition + estOptTextBytes r.series +
  estOptTextBytes r.volume + estOptTextBytes r.totalVolumes +
  estOptTextBytes r.issue + estOptTextBytes r.chapterNumber +
  estOptTextBytes r.publisher + estOptTextBytes r.publisherPlace +
  estOptTextBytes r.institution + estOptTextBytes r.conferenceName +
  estOptTextBytes r.conferenceLocation + estOptTextBytes r.reportNumber +
  estOptTextBytes r.version + estOptTextBytes r.genre +
  estOptTextBytes r.medium + estOptTextBytes r.handle +
  estOptTextBytes r.platform + estOptTextBytes r.legalCitation +
  estOptTextBytes r.court + estOptTextBytes r.jurisdiction +
  estOptTextBytes r.originalSource + estOptTextBytes r.note +
  (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
  (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0 +
  (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0

def chicago18RecordBibJsonBytes (r : Chicago18Record) : Nat :=
  10 * estJsonTextBytes r.id + 2 * chicago18RecordBodyBytes r + 256

def chicago18RecordFullNoteJsonBytes (r : Chicago18Record) : Nat :=
  2 * chicago18RecordBodyBytes r + 192

def chicago18RecordShortNoteJsonBytes (r : Chicago18Record) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators + estCustomRolesJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors + estCustomRolesJsonBytes r.editors
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let authMax := max creatorLen editorLen
  let titleMax := max titleLen shortLen
  2 * (authMax + titleMax) + 128

def chicago18RecordInTextJsonBytes (r : Chicago18Record) : Nat :=
  if r.isNoteOrTextOnly then
    2 * chicago18RecordBodyBytes r + 192
  else
    chicago18RecordShortNoteJsonBytes r

def noteClusterBaseBytes : Nat := 128

/-- Charge `fullNoteBytes` once per record in `baseBytes` (NB) plus `shortNoteBytes` per cluster item. -/
def exceedsEstimatedOutputChicago18 (doc : Chicago18Document) (maxEstBytes : Nat) : Bool :=
  match doc.system with
  | .notesBib =>
    let baseBytes := doc.records.foldl (fun acc r =>
      acc + chicago18RecordBibJsonBytes r + chicago18RecordFullNoteJsonBytes r) 0
    let clusterNoteOverhead := doc.clusters.length * noteClusterBaseBytes
    let pairs := doc.records.map fun r => (r.id, chicago18RecordShortNoteJsonBytes r)
    exceedsEstimatedOutputPairs pairs (baseBytes + clusterNoteOverhead) doc.clusters maxEstBytes
  | .authorDate =>
    let baseBytes := doc.records.foldl (fun acc r => acc + chicago18RecordBibJsonBytes r) 0
    let pairs := doc.records.map fun r => (r.id, chicago18RecordInTextJsonBytes r)
    exceedsEstimatedOutputPairs pairs baseBytes doc.clusters maxEstBytes

end CampCite.CLI
