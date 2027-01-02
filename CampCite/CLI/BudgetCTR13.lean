import CampCite.CTR13.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

def ctrRecordInTextJsonBytes (r : CampCite.CTR13.CTRRecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let titleLen := estWorkTitleJsonBytes r.title
  let idLen := estOptTextBytes r.identifier
  let titleWorkLen := if r.ctrSection == .g15 then titleLen + idLen else max titleLen idLen
  let contLen := (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0
  let urlLen := (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  2 * max creatorLen (max titleWorkLen (max contLen (max urlLen doiLen))) + 128

def ctrRecordBibJsonBytes (r : CampCite.CTR13.CTRRecord) : Nat :=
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
  10 * estJsonTextBytes r.id + 2 * body + 192

end CampCite.CLI
