import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Audiovisual

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

private def roleDisplayPair : ContributorRole → Option (CleanText × CleanText)
  | .author => none
  | .editor => some (ct "Ed.", ct "Eds.")
  | .translator => some (ct "Trans.", ct "Trans.")
  | .compiler => some (ct "Comp.", ct "Comps.")
  | .illustrator => some (ct "Illus.", ct "Illus.")
  | .narrator => some (ct "Narrator", ct "Narrators")
  | .custom lbl =>
    let norm := foldSortChars lbl.chars
    if norm == "director".toList then some (ct "Director", ct "Directors")
    else if norm == "executive producer".toList || norm == "executive_producer".toList ||
            norm == "executiveproducer".toList then
      some (ct "Executive Producer", ct "Executive Producers")
    else if norm == "producer".toList then some (ct "Producer", ct "Producers")
    else if norm == "host".toList then some (ct "Host", ct "Hosts")
    else if norm == "presenter".toList then some (ct "Presenter", ct "Presenters")
    else if norm == "speaker".toList then some (ct "Speaker", ct "Speakers")
    else if norm == "writer".toList then some (ct "Writer", ct "Writers")
    else if norm == "narrator".toList then some (ct "Narrator", ct "Narrators")
    else if norm == "performer".toList then some (ct "Performer", ct "Performers")
    else if norm == "creator".toList then some (ct "Creator", ct "Creators")
    else
      let cap := renderContainerTitle false { text := lbl }
      if cap.isEmpty then none
      else
        let plur := match cap.chars.getLast? with
          | some 's' => cap
          | _ => CleanText.append cap (ct "s")
        some (cap, plur)

private def contributorRoleKey : Contributor → List Char
  | .person p =>
    match roleDisplayPair p.role with
    | some (s, _) => foldSortChars s.chars
    | none => []
  | .organisation _ => []

private def contributorRoleLabel (plural : Bool) : Contributor → Option CleanText
  | .person p => (roleDisplayPair p.role).map (fun (s, pl) => if plural then pl else s)
  | .organisation _ => none

private structure IndexedAvEntry where
  key : ContributorSortKey
  idx : Nat
  contrib : Contributor
  roleOpt : Option CleanText

private def zipAvEntries (n : Nat) : List Contributor → List IndexedAvEntry
  | [] => []
  | c :: rest =>
    { key := contributorSortKey c
      idx := n
      contrib := c
      roleOpt := contributorRoleLabel false c } :: zipAvEntries (n + 1) rest

private def coalesceAvSorted : List IndexedAvEntry → List (Nat × Contributor × List CleanText)
  | [] => []
  | first :: rest =>
    let initRoles : List CleanText := match first.roleOpt with | some r => [r] | none => []
    let initSeen : KeySet (List Char) := match first.roleOpt with
      | some r => KeySet.empty.insert cmpCharList r.chars
      | none => .empty
    let rec go (curKey : ContributorSortKey) (curIdx : Nat) (curC : Contributor)
        (seenRoles : KeySet (List Char)) (revRoles : List CleanText) :
        List IndexedAvEntry → List (Nat × Contributor × List CleanText)
      | [] => [(curIdx, curC, revRoles.reverse)]
      | e :: es =>
        if e.key == curKey then
          match e.roleOpt with
          | some r =>
            if seenRoles.contains cmpCharList r.chars then
              go curKey curIdx curC seenRoles revRoles es
            else
              go curKey curIdx curC (seenRoles.insert cmpCharList r.chars) (r :: revRoles) es
          | none => go curKey curIdx curC seenRoles revRoles es
        else
          let nextRoles := match e.roleOpt with | some r => [r] | none => []
          let nextSeen := match e.roleOpt with
            | some r => KeySet.empty.insert cmpCharList r.chars
            | none => .empty
          (curIdx, curC, revRoles.reverse) :: go e.key e.idx e.contrib nextSeen nextRoles es
    go first.key first.idx first.contrib initSeen initRoles rest

private def mergeAvRoles (cs : List Contributor) : List (Contributor × List CleanText) :=
  let indexed := zipAvEntries 0 cs
  let byKey := mergeSort
    (fun a b => lexOrd (cmpContributorSortKey a.key b.key) (cmpNat a.idx b.idx)) indexed
  let coalesced := coalesceAvSorted byKey
  let byOrder := mergeSort (fun a b => cmpNat a.1 b.1) coalesced
  byOrder.map (fun (_, c, rs) => (c, rs))

/-- APA 7th §10.12–10.14: single-role plural `(Directors)` or mixed-role `Writer, A. (Writer), & Director, B. (Director)`. -/
def formatAvCreators (cs : List Contributor) (hasEtAl : Bool := false) : CleanText :=
  if cs.isEmpty then CleanText.empty
  else
    let rKeys := cs.map contributorRoleKey
    if rKeys.all List.isEmpty then
      joinRefAuthorsWithEtAl hasEtAl (cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty))
    else
      match rKeys with
      | k0 :: ks =>
        if !k0.isEmpty && ks.all (fun k => k == k0) then
          let names := joinRefAuthorsWithEtAl hasEtAl (cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty))
          match cs.head?.bind (contributorRoleLabel (cs.length > 1)) with
          | some lbl => CleanText.concat [names, ct " (", lbl, ct ")"]
          | none => names
        else
          let merged := mergeAvRoles cs
          let entries := merged.filterMap fun (c, roles) =>
            let nm := contributorRefNameAPA c
            if nm.isEmpty then none
            else if roles.isEmpty then some nm
            else some (CleanText.concat [nm, ct " (", CleanText.intercalate (ct " & ") roles, ct ")"])
          joinRefAuthorsWithEtAl hasEtAl entries
      | [] => CleanText.empty

private def formatAvHead (r : APARecord) (suffix : Option Char)
    (titleSegs : List APASegment) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.formatRefDate r.apaSection r.date suffix r.isOngoing, ct ")."]
  let avCs := avPrimaryCreators r
  let handleOpt := r.handle.bind normalizeHandleAPA?
  let creatorText : CleanText :=
    if !avCs.isEmpty then
      let cStr := formatAvCreators avCs r.hasEtAl
      match handleOpt with
      | some h => CleanText.concat [cStr, ct " [", h, ct "]."]
      | none => appendPeriodSafe cStr
    else match handleOpt with
      | some h => appendPeriodSafe h
      | none =>
        let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
        if !eds.isEmpty then
          let edStr := joinRefAuthorsWithEtAl r.hasEtAl (eds.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty))
          let lbl := if eds.length > 1 then ct " (Eds.)." else ct " (Ed.)."
          CleanText.append edStr lbl
        else CleanText.empty
  if creatorText.isEmpty then
    if titleSegs.isEmpty then [.plain dateParen]
    else titleSegs ++ [.plain (CleanText.append (ct " ") dateParen)]
  else
    if titleSegs.isEmpty then
      [.plain (CleanText.concat [creatorText, ct " ", dateParen])]
    else
      [.plain (CleanText.concat [creatorText, ct " ", dateParen, ct " "])] ++ titleSegs

private def bracketOnlyTitleSegs (r : APARecord) (defaultBracket : CleanText)
    (partOpt : Option CleanText := none) : List APASegment :=
  let br := stripLeadingSpaceClean (stackedBracketsText r.descriptors r.genre (some defaultBracket))
  let segs : List APASegment :=
    match partOpt.bind nonEmptyField? with
    | some pl =>
      let plSeg := CleanText.concat [ct "(", pl, ct ")"]
      if br.isEmpty then [.plain plSeg]
      else [.plain (CleanText.concat [plSeg, ct " ", br])]
    | none =>
      if br.isEmpty then [] else [.plain br]
  if segs.isEmpty then [] else titleWithSuffixSegs [] segs

private def formatAvStandalone (r : APARecord) (suffix : Option Char)
    (defaultBracket : CleanText) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then bracketOnlyTitleSegs r defaultBracket
    else
      let tb := CleanText.concat
        [translatedTitleText r, stackedBracketsText r.descriptors r.genre (some defaultBracket)]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAvHead r suffix titleSegs
  let pubPart : List APASegment :=
    match r.publisher, r.containerTitle with
    | some pub, some plat =>
      if sameEntity pub plat.text then publisherSegs r (some pub)
      else publisherSegs r (some pub) ++ publisherSegs r (some plat.text) false
    | some pub, none => publisherSegs r (some pub)
    | none, some plat => publisherSegs r (some plat.text)
    | none, none => publisherSegs r r.institution
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle true
  head ++ pubPart ++ avail ++ orig

private def formatAvEpisode (r : APARecord) (suffix : Option Char)
    (defaultBracket : CleanText) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then bracketOnlyTitleSegs r defaultBracket r.partLabel
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let partSeg : List APASegment := match r.partLabel.bind nonEmptyField? with
        | some pl => [.plain (CleanText.concat [ct " (", pl, ct ")"])]
        | none => []
      let brackets := stackedBracketsText r.descriptors r.genre (some defaultBracket)
      let brSeg : List APASegment := if brackets.isEmpty then [] else [.plain brackets]
      titleWithSuffixSegs [.plain titleTxt] (transSeg ++ partSeg ++ brSeg)
  let head := formatAvHead r suffix titleSegs
  let avCs := avPrimaryCreators r
  let leadIsExecOnly := !avCs.isEmpty && avCs.all isExecProducer
  let execProds := if leadIsExecOnly then [] else r.otherContributors.filter isExecProducer
  let seriesPart : List APASegment := match r.containerTitle with
    | none => []
    | some c =>
      let sTitle := renderContainerSentence r.containerPreserveCase c
      if sTitle.isEmpty then []
      else
        let epNames := execProds.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
        let epSeg : List APASegment :=
          if epNames.isEmpty then []
          else
            let lbl := if epNames.length == 1 then ct "Executive Producer" else ct "Executive Producers"
            [.plain (CleanText.concat [joinNaturalNamesAPA epNames, ct " (", lbl, ct "), "])]
        [.plain (ct " ")] ++ appendTerminalPeriodSegs ([.plain (ct "In ")] ++ epSeg ++ [.italic sTitle])
  let pubOpt := match r.publisher with | some p => some p | none => r.institution
  let pubPart := publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ seriesPart ++ pubPart ++ avail

def formatFilm (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatAvStandalone r suffix (ct "Film")

def formatTvEpisode (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatAvEpisode r suffix (ct "TV series episode")

def formatPodcast (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatAvStandalone r suffix (ct "Audio podcast")

def formatPodcastEpisode (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatAvEpisode r suffix (ct "Audio podcast episode")

def formatVideo (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatAvStandalone r suffix (ct "Video")

/-- APA 7th §10.13: standalone album (`*Title* [Album]`) or song on album (`Title [Song]. On *Album*.`). -/
def formatMusic (r : APARecord) (suffix : Option Char) : List APASegment :=
  let albumOpt := r.containerTitle.bind fun c =>
    let atxt := renderContainerSentence r.containerPreserveCase c
    if atxt.isEmpty then none else some atxt
  match albumOpt with
  | none =>
    let titleTxt := renderTitleSentence r.titlePreserveCase r.title
    let titleSegs : List APASegment :=
      if titleTxt.isEmpty then bracketOnlyTitleSegs r (ct "Album")
      else
        let tb := CleanText.concat
          [translatedTitleText r, stackedBracketsText r.descriptors r.genre (some (ct "Album"))]
        let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
        titleWithSuffixSegs [.italic titleTxt] tbSeg
    let head := formatAvHead r suffix titleSegs
    let pubPart := publisherSegs r (r.publisher.orElse (fun _ => r.institution))
    let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
    let orig := originalWorkSegments r.originalDate r.originalTitle true (ct "recorded")
    head ++ pubPart ++ avail ++ orig
  | some albumTitle =>
    let titleTxt := renderTitleSentence r.titlePreserveCase r.title
    let titleSegs : List APASegment :=
      if titleTxt.isEmpty then bracketOnlyTitleSegs r (ct "Song")
      else
        let tb := CleanText.concat
          [translatedTitleText r, stackedBracketsText r.descriptors r.genre (some (ct "Song"))]
        let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
        titleWithSuffixSegs [.plain titleTxt] tbSeg
    let head := formatAvHead r suffix titleSegs
    let onSeg := [.plain (ct " ")] ++ appendTerminalPeriodSegs [.plain (ct "On "), .italic albumTitle]
    let pubPart := publisherSegs r (r.publisher.orElse (fun _ => r.institution))
    let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
    let orig := originalWorkSegments r.originalDate r.originalTitle false (ct "recorded")
    head ++ onSeg ++ pubPart ++ avail ++ orig

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required audiovisual work title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Audiovisual
