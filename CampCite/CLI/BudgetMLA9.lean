import CampCite.MLA9.Section
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

def mlaContainerJsonBytes (c : CampCite.MLA9.MLAContainer) : Nat :=
  let body :=
    (c.title.map (fun t => estJsonTextBytes t.text)).getD 0 +
    contributorsJsonBytes c.contributors +
    estCustomRolesJsonBytes c.contributors +
    estOptTextBytes c.version +
    estOptTextBytes c.number +
    estOptTextBytes c.volume +
    estOptTextBytes c.issue +
    estOptTextBytes c.publisher +
    estSeasonJsonBytes c.date +
    estOptTextBytes c.location +
    (c.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (c.doi.map (fun d => estJsonTextBytes d.raw)).getD 0 +
    (c.url.map (fun u => estJsonTextBytes u.raw)).getD 0 +
    estOptPartialDateSeasonBytes c.accessedDate
  body + 64

def mla9RecordInTextJsonBytes (r : CampCite.MLA9.MLARecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators + estCustomRolesJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors + estCustomRolesJsonBytes r.editors
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let handleLen := estOptTextBytes r.handle
  let genreLen := estOptTextBytes r.genre
  let urlLen := max
    ((r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0)
    ((r.url.map (fun u => estJsonTextBytes u.raw)).getD 0)
  let c2Len := (r.secondContainer.map mlaContainerJsonBytes).getD 0
  let authMax := max (max creatorLen editorLen) handleLen
  let workMax := max (max (max titleLen shortLen) genreLen) urlLen
  2 * (authMax + workMax + c2Len) + 128

def mla9RecordBibJsonBytes (r : CampCite.MLA9.MLARecord) : Nat :=
  let unsupLen := match r.mlaSection with
    | .explicitlyUnsupported sid => estJsonTextBytes sid
    | _ => 0
  let body :=
    unsupLen +
    contributorsJsonBytes r.creators + estCustomRolesJsonBytes r.creators +
    contributorsJsonBytes r.editors + estCustomRolesJsonBytes r.editors +
    contributorsJsonBytes r.translators + estCustomRolesJsonBytes r.translators +
    contributorsJsonBytes r.otherContributors + estCustomRolesJsonBytes r.otherContributors +
    estWorkTitleJsonBytes r.title +
    (r.shortTitle.map estWorkTitleJsonBytes).getD 0 +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.version +
    estOptTextBytes r.number +
    estOptTextBytes r.volume +
    estOptTextBytes r.issue +
    estOptTextBytes r.publisher +
    estOptTextBytes r.publisherPlace +
    estSeasonJsonBytes r.date +
    estOptPartialDateSeasonBytes r.originalDate +
    estOptTextBytes r.location +
    (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0 +
    (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0 +
    estOptPartialDateSeasonBytes r.accessedDate +
    estOptTextBytes r.genre +
    estOptTextBytes r.institution +
    estOptTextBytes r.handle +
    (r.secondContainer.map mlaContainerJsonBytes).getD 0
  10 * estJsonTextBytes r.id + 2 * body + 256

end CampCite.CLI
