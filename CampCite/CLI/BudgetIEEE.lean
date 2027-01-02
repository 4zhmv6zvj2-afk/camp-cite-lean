import CampCite.IEEE.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

def ieeeRecordInTextJsonBytes (r : CampCite.IEEE.IEEERecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let legalLen := estOptTextBytes r.legalCitation
  let authMax := max creatorLen editorLen
  let workMax := max (max titleLen shortLen) legalLen
  2 * max authMax workMax + 128

def ieeeRecordBibJsonBytes (r : CampCite.IEEE.IEEERecord) : Nat :=
  let unsupLen := match r.ieeeSection with
    | .explicitlyUnsupported sid => estJsonTextBytes sid
    | _ => 0
  let body :=
    unsupLen +
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    contributorsJsonBytes r.translators +
    estSeasonJsonBytes r.date +
    estOptPartialDateSeasonBytes r.conferenceDate +
    estOptPartialDateSeasonBytes r.accessedDate +
    estWorkTitleJsonBytes r.title +
    (r.shortTitle.map estWorkTitleJsonBytes).getD 0 +
    estOptTextBytes r.translatedTitle + estOptTextBytes r.originalLanguage +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.edition + estOptTextBytes r.series +
    estOptTextBytes r.volume + estOptTextBytes r.issue +
    estOptTextBytes r.partLabel + estOptTextBytes r.chapterNumber +
    estOptTextBytes r.sectionNumber + estOptTextBytes r.articleNumber +
    estOptTextBytes r.publisher + estOptTextBytes r.publisherPlace +
    estOptTextBytes r.institution + estOptTextBytes r.department +
    estOptTextBytes r.conferenceName + estOptTextBytes r.conferenceLocation +
    estOptTextBytes r.reportNumber + estOptTextBytes r.paperNumber +
    estOptTextBytes r.patentNumber + estOptTextBytes r.standardNumber +
    estOptTextBytes r.version + estOptTextBytes r.repository +
    estOptTextBytes r.medium + estOptTextBytes r.genre +
    estOptTextBytes r.courseCode + estOptTextBytes r.semester +
    estOptTextBytes r.arxivId + estOptTextBytes r.legalCitation +
    estOptTextBytes r.court + estOptTextBytes r.jurisdiction +
    estOptTextBytes r.note +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0 +
    (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  10 * estJsonTextBytes r.id + 2 * body + 256

end CampCite.CLI
