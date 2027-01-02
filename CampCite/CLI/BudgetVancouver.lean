import CampCite.Vancouver.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

def vancouverRecordInTextJsonBytes (r : CampCite.Vancouver.VancouverRecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators + estCustomRolesJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors + estCustomRolesJsonBytes r.editors
  let titleLen := estWorkTitleJsonBytes r.title
  if r.vancouverSection.isPersonalComm then
    let noteLen := estOptTextBytes r.note
    let seasonLen := estSeasonJsonBytes r.date
    2 * (creatorLen + editorLen + titleLen + noteLen + seasonLen) + 192
  else
    2 * max (max creatorLen editorLen) titleLen + 128

def vancouverRecordBibJsonBytes (r : CampCite.Vancouver.VancouverRecord) : Nat :=
  let unsupLen := match r.vancouverSection with
    | .explicitlyUnsupported sid => estJsonTextBytes sid
    | _ => 0
  let body :=
    unsupLen +
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    contributorsJsonBytes r.translators +
    estCustomRolesJsonBytes r.creators + estCustomRolesJsonBytes r.editors +
    estCustomRolesJsonBytes r.translators +
    estSeasonJsonBytes r.date +
    estOptPartialDateSeasonBytes r.updatedDate +
    estOptPartialDateSeasonBytes r.accessedDate +
    estOptPartialDateSeasonBytes r.eventDate +
    estWorkTitleJsonBytes r.title +
    estOptTextBytes r.translatedTitle + estOptTextBytes r.originalLanguage +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.edition + estOptTextBytes r.series +
    estOptTextBytes r.volume + estOptTextBytes r.issue +
    estOptTextBytes r.partLabel + estOptTextBytes r.supplement +
    estOptTextBytes r.articleNumber +
    estOptTextBytes r.publisher + estOptTextBytes r.publisherPlace +
    estOptTextBytes r.institution +
    estOptTextBytes r.eventName + estOptTextBytes r.eventLocation +
    estOptTextBytes r.reportNumber +
    estOptTextBytes r.patentNumber + estOptTextBytes r.patentCountry +
    estOptTextBytes r.degreeType + estOptTextBytes r.medium +
    estOptTextBytes r.version + estOptTextBytes r.repository +
    estOptTextBytes r.legalCitation + estOptTextBytes r.sectionColumn +
    estOptTextBytes r.scale + estOptTextBytes r.extent +
    estOptTextBytes r.pmid + estOptTextBytes r.pmcid +
    estOptTextBytes r.note +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0 +
    (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  10 * estJsonTextBytes r.id + 2 * body + 256

end CampCite.CLI
