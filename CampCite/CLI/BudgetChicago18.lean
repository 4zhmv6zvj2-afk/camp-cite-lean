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
  let transLen := contributorsJsonBytes r.translators + estCustomRolesJsonBytes r.translators
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let contLen := (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0
  let locLen := (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0
  let secExtra := match r.chicagoSection with
    | .ch14_personal_comm => estOptTextBytes r.genre + estOptTextBytes r.medium
    | .ch14_generative_ai => estOptTextBytes r.publisher + estSeasonJsonBytes r.date
    | _ => 0
  let authMax := max creatorLen (max editorLen transLen)
  let titleMax := max titleLen (max shortLen contLen)
  2 * (authMax + titleMax + locLen + secExtra) + 128

def chicago18RecordInTextJsonBytes (r : Chicago18Record) : Nat :=
  if r.isNoteOrTextOnly then
    2 * chicago18RecordBodyBytes r + 192
  else
    chicago18RecordShortNoteJsonBytes r

def noteClusterBaseBytes : Nat := 128

/-- Charge `fullNoteBytes` once per record in `baseBytes` (NB) plus `shortNoteBytes` per cluster item and `fullNoteBytes` per `secondaryOf` target. -/
def exceedsEstimatedOutputChicago18 (doc : Chicago18Document) (maxEstBytes : Nat) : Bool :=
  match doc.system with
  | .notesBib =>
    let baseBytes := doc.records.foldl (fun acc r =>
      acc + chicago18RecordBibJsonBytes r + chicago18RecordFullNoteJsonBytes r) 0
    let clusterNoteOverhead := doc.clusters.length * noteClusterBaseBytes
    let pairs := doc.records.map fun r => (r.id, chicago18RecordShortNoteJsonBytes r)
    let secPairs := doc.records.map fun r => (r.id, chicago18RecordFullNoteJsonBytes r)
    exceedsEstimatedOutputPairs pairs (baseBytes + clusterNoteOverhead) doc.clusters maxEstBytes
      (secPairs := some secPairs)
  | .authorDate =>
    let baseBytes := doc.records.foldl (fun acc r => acc + chicago18RecordBibJsonBytes r) 0
    let pairs := doc.records.map fun r => (r.id, chicago18RecordInTextJsonBytes r)
    exceedsEstimatedOutputPairs pairs baseBytes doc.clusters maxEstBytes

end CampCite.CLI
