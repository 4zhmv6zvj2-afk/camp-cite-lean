import CampCite.CTR13.Plan
import CampCite.APA7.Plan
import CampCite.APA7.Ch10_SocialWeb
import CampCite.HarvardAU.Plan
import CampCite.IEEE.Plan
import CampCite.Export.WireDispatch

namespace CampCite.CLI

open CampCite.Core
open CampCite.Export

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

private def estPartialDateSeasonBytes (d : PartialDate) : Nat :=
  match d.season with
  | none => 0
  | some s =>
    s.chars.foldl (fun acc c => acc + if c == '-' then 3 else estJsonCharBytes c) 0

private def estOptPartialDateSeasonBytes (od : Option PartialDate) : Nat :=
  (od.map estPartialDateSeasonBytes).getD 0

private def estSeasonJsonBytes : DateStatus → Nat
  | .published d | .advanceOnline d => estPartialDateSeasonBytes d
  | _ => 0

private def estCustomRolesJsonBytes (cs : List Contributor) : Nat :=
  cs.foldl (fun acc c => acc + match c with
    | .person { role := .custom lbl, .. } => estJsonTextBytes lbl + 4
    | _ => 0) 0

private def estWorkTitleJsonBytes (wt : WorkTitle) : Nat :=
  let body := wt.tokens.foldl (fun acc tok =>
    acc + match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t =>
        estJsonTextBytes t) 0
  body + wt.tokens.length

private def estWorkTitleEmojiSplitBytes (wt : WorkTitle) : Nat :=
  let (_, _, splits) := wt.tokens.foldl (fun (inEm, hasPrev, acc) tok =>
    let chars := match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t => t.chars
    let (inEm', hasPrev', d) :=
      CampCite.APA7.Ch10_SocialWeb.estEmojiSplitTransitions inEm hasPrev chars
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
  let idLen := estOptTextBytes r.identifier
  let titleWorkLen := if r.ctrSection == .g15 then titleLen + idLen else max titleLen idLen
  let contLen := (r.containerTitle.map (fun c => estJsonTextBytes c.text)).getD 0
  let urlLen := (r.url.map (fun u => estJsonTextBytes u.raw)).getD 0
  let doiLen := (r.doi.map (fun d => estJsonTextBytes d.raw)).getD 0
  2 * max creatorLen (max titleWorkLen (max contLen (max urlLen doiLen))) + 128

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
  10 * estJsonTextBytes r.id + 2 * body + 192

private def apaRecordInTextJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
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

private def apaRecordBibJsonBytes (r : CampCite.APA7.APARecord) : Nat :=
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

private def harvardAURecordInTextJsonBytes (r : CampCite.HarvardAU.HarvardAURecord) : Nat :=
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

private def harvardAURecordBibJsonBytes (r : CampCite.HarvardAU.HarvardAURecord) : Nat :=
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

private def ieeeRecordInTextJsonBytes (r : CampCite.IEEE.IEEERecord) : Nat :=
  let creatorLen := contributorsJsonBytes r.creators
  let editorLen := contributorsJsonBytes r.editors
  let titleLen := estWorkTitleJsonBytes r.title
  let shortLen := (r.shortTitle.map estWorkTitleJsonBytes).getD 0
  let legalLen := estOptTextBytes r.legalCitation
  let authMax := max creatorLen editorLen
  let workMax := max (max titleLen shortLen) legalLen
  2 * max authMax workMax + 128

private def ieeeRecordBibJsonBytes (r : CampCite.IEEE.IEEERecord) : Nat :=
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

private def itemExtraJsonBytes (isQuote : Bool) (it : CitationItem) : Nat :=
  let body :=
    estOptTextBytes it.prefixText +
    estOptTextBytes it.suffixText +
    (it.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (it.primaryLocator.map (fun l => estJsonTextBytes l.renderInText)).getD 0
  let ridLen := estJsonTextBytes it.recordId
  let invalidLoc := match it.locator with
    | some l => if !l.isValid then ridLen + 160 else 0
    | none => 0
  let invalidPrimLoc := match it.primaryLocator with
    | some l => if !l.isValid then ridLen + 160 else 0
    | none => 0
  let hasValidLoc := match it.locator with
    | some l => l.isValid
    | none => false
  let quoteDiag := if isQuote && !hasValidLoc then ridLen + 192 else 0
  let selfSecDiag := if it.secondaryOf == some it.recordId then ridLen + 160 else 0
  2 * body + 96 + invalidLoc + invalidPrimLoc + quoteDiag + selfSecDiag

private def ieeeSecondaryDiagBytes (it : CitationItem) : Nat :=
  if it.secondaryOf.isSome then estJsonTextBytes it.recordId + 192 else 0

private def unknownIdJsonBytes (rid : RecordId) : Nat :=
  4 * estJsonTextBytes rid + 256

private def dedupMaxWeight : List (RecordId × Nat) → List (RecordId × Nat)
  | [] => []
  | [p] => [p]
  | (k1, w1) :: (k2, w2) :: rest =>
    if k1 == k2 then dedupMaxWeight ((k1, max (max w1 w2) (unknownIdJsonBytes k1)) :: rest)
    else (k1, w1) :: dedupMaxWeight ((k2, w2) :: rest)
termination_by xs => xs.length

private def exceedsEstimatedOutputPairs (pairs : List (RecordId × Nat)) (bibBytes : Nat)
    (clusters : List CitationCluster) (maxEstBytes : Nat)
    (chargeUnsupSec : Bool := false) : Bool :=
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  let tree := bstOfSorted (dedupMaxWeight sorted)
  let weightOf (rid : RecordId) : Nat :=
    match bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid tree with
    | some (_, w) => w
    | none => unknownIdJsonBytes rid
  let totalEst := clusters.foldl (fun acc c =>
    let isQuote := c.mode == .quote
    let clusterBase := estJsonTextBytes c.id + 48 + (if c.items.isEmpty then 160 else 0)
    c.items.foldl (fun acc2 it =>
      let secW := match it.secondaryOf with
        | some sid => weightOf sid
        | none => 0
      let ieeeSecExtra := if chargeUnsupSec then ieeeSecondaryDiagBytes it else 0
      acc2 + weightOf it.recordId + secW + itemExtraJsonBytes isQuote it + ieeeSecExtra)
      (acc + clusterBase)) bibBytes
  totalEst > maxEstBytes

def exceedsEstimatedOutput (req : StyleRequest) (maxEstBytes : Nat) : Bool :=
  match req with
  | .ctr13 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + ctrRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ctrRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .apa7 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + apaRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, apaRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .harvardAU doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + harvardAURecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, harvardAURecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .ieee doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + ieeeRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ieeeRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes true

end CampCite.CLI
