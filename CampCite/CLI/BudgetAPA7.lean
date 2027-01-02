import CampCite.APA7.Section
import CampCite.APA7.Ch10_SocialWeb
import CampCite.CLI.BudgetCore

namespace CampCite.CLI

open CampCite.Core

private def estWorkTitleEmojiSplitBytes (wt : WorkTitle) : Nat :=
  let (_, _, splits) := wt.tokens.foldl (fun (inEm, hasPrev, acc) tok =>
    let chars := match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t => t.chars
    let (inEm', hasPrev', d) :=
      CampCite.APA7.Ch10_SocialWeb.estEmojiSplitTransitions inEm hasPrev chars
    (inEm', hasPrev', acc + d)) (false, false, 0)
  (splits + 1) * 32

def apaRecordInTextJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let otherLen := contributorsJsonBytes r.otherContributors
  let editorLen := contributorsJsonBytes r.editors
  let pubLen := estOptTextBytes r.publisher
  let handleLen := estOptTextBytes r.handle
  let legalLen := estOptTextBytes r.legalCitation
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let locLen := (r.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0
  let urlLen := (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  let genreLen := estOptTextBytes r.genre
  let authMax := max (max creatorLen otherLen) (max editorLen (max pubLen handleLen))
  let workCore :=
    if r.apaSection == .ch11_6_constitutions then titleLen + legalLen + locLen
    else max titleLen (max legalLen locLen)
  let workMax := max (max workCore shortLen) (max urlLen doiLen)
  2 * (max authMax workMax + genreLen) + 128

def apaRecordBibJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
  let descLen := r.descriptors.foldl (fun acc t => acc + estJsonTextBytes t + 2) 0
  let body :=
    contributorsJsonBytes r.creators + contributorsJsonBytes r.editors +
    contributorsJsonBytes r.translators + contributorsJsonBytes r.otherContributors +
    estCustomRolesJsonBytes r.creators + estCustomRolesJsonBytes r.editors +
    estCustomRolesJsonBytes r.translators + estCustomRolesJsonBytes r.otherContributors +
    estSeasonJsonBytes r.date +
    estWorkTitleJsonBytes r.title +
    (r.originalTitle.map estWorkTitleJsonBytes).getD 0 +
    estOptTextBytes r.translatedTitle +
    (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0 +
    estOptTextBytes r.volumeTitle + estOptTextBytes r.collectionTitle +
    estOptTextBytes r.edition + estOptTextBytes r.volume +
    estOptTextBytes r.issue + estOptTextBytes r.supplement +
    estOptTextBytes r.articleNumber + estOptTextBytes r.partLabel +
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
  10 * estJsonTextBytes r.id + 2 * body + emojiOverhead + 192

end CampCite.CLI
