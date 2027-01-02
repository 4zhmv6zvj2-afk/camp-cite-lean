import CampCite.HarvardAU.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

def harvardAURecordInTextJsonBytes (r : CampCite.HarvardAU.HarvardAURecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators + estCustomRolesJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors + estCustomRolesJsonBytes r.editors
  let transLen := contributorsJsonBytes r.translators + estCustomRolesJsonBytes r.translators
  let otherLen := contributorsJsonBytes r.otherContributors + estCustomRolesJsonBytes r.otherContributors
  let handleLen := estOptTextBytes r.handle
  let legalLen := estOptTextBytes r.legalCitation + estOptTextBytes r.jurisdiction
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let contLen := (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0
  let genreLen := estOptTextBytes r.genre
  let seasonLen := estSeasonJsonBytes r.date + estOptPartialDateSeasonBytes r.conferenceDate
  let urlLen := (r.url.map (fun u => 3 * estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  let authMax := max (max creatorLen editorLen) (max (max transLen otherLen) handleLen)
  let workMax := max (max titleLen shortLen) (max (max contLen legalLen) (max urlLen doiLen))
  2 * (max authMax workMax + genreLen + seasonLen) + 128

def harvardAURecordBibJsonBytes (r : CampCite.HarvardAU.HarvardAURecord) : Nat :=
  let descLen := r.descriptors.foldl (fun acc t => acc + estJsonTextBytes t + 2) 0
  let urlLen := (r.url.map (fun u => 3 * estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  let unsupLen := match r.harvardSection with
    | .explicitlyUnsupported sid => estJsonTextBytes sid
    | _ => 0
  let body :=
    unsupLen +
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    contributorsJsonBytes r.translators + contributorsJsonBytes r.otherContributors +
    estCustomRolesJsonBytes r.creators + estCustomRolesJsonBytes r.editors +
    estCustomRolesJsonBytes r.translators + estCustomRolesJsonBytes r.otherContributors +
    estSeasonJsonBytes r.date +
    estOptPartialDateSeasonBytes r.conferenceDate +
    estOptPartialDateSeasonBytes r.accessedDate +
    estWorkTitleJsonBytes r.title +
    (r.shortTitle.map estWorkTitleJsonBytes).getD 0 +
    estOptTextBytes r.translatedTitle +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.edition + estOptTextBytes r.volume +
    estOptTextBytes r.issue + estOptTextBytes r.supplement +
    estOptTextBytes r.articleNumber + estOptTextBytes r.partLabel +
    estOptTextBytes r.publisher + estOptTextBytes r.publisherPlace +
    estOptTextBytes r.institution + estOptTextBytes r.archive +
    estOptTextBytes r.archiveId + estOptTextBytes r.reportNumber +
    estOptTextBytes r.version + estOptTextBytes r.genre + descLen +
    estOptTextBytes r.handle + estOptTextBytes r.conferenceName +
    estOptTextBytes r.conferenceLocation + estOptTextBytes r.jurisdiction +
    estOptTextBytes r.legalCitation + estOptTextBytes r.court +
    estOptTextBytes r.arxivId +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    urlLen + doiLen
  10 * estJsonTextBytes r.id + 2 * body + 256

end CampCite.CLI
