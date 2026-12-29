import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatFields

namespace CampCite.APA7

open CampCite.Core
open CampCite.APA7.FormatCommon

namespace FormatMeta

def isExecProducerRole : ContributorRole → Bool
  | .custom lbl =>
    let low := foldSortChars lbl.chars
    low == "executive producer".toList || low == "executive_producer".toList ||
    low == "executiveproducer".toList
  | _ => false

def isExecProducer : Contributor → Bool
  | .person p => isExecProducerRole p.role
  | .organisation _ => false

def avPrimaryCreators (r : APARecord) : List Contributor :=
  let cs := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
  if !cs.isEmpty then cs
  else
    let oth := r.otherContributors.filterMap Core.FormatNormalize.normalizeContributor?
    if oth.isEmpty then []
    else
      match r.apaSection with
      | .ch10_12_tv_episode | .ch10_13_podcast_episode =>
        let nonEp := oth.filter (fun c => !isExecProducer c)
        if nonEp.isEmpty then oth else nonEp
      | _ => oth

def dedupeContributors (cs : List Contributor) : List Contributor :=
  let rec go (seen : KeySet ContributorSortKey) : List Contributor → List Contributor
    | [] => []
    | c :: rest =>
      let k := contributorSortKey c
      if seen.contains cmpContributorSortKey k then go seen rest
      else c :: go (seen.insert cmpContributorSortKey k) rest
  go .empty cs

/-- Resolve primary creators & optional lead role suffix across all APA 7th sections. -/
def effectiveCreators (r : APARecord) : List Contributor × Option CleanText :=
  if r.apaSection.isLegal then ([], none)
  else if r.apaSection.isAudiovisual then
    let av := dedupeContributors (avPrimaryCreators r)
    if !av.isEmpty then (av, none)
    else
      match r.handle.bind (normalizeHandleForRecordAPA? r) with
      | some hn =>
        ([.person { surname := hn, initials := CleanText.empty, isMononym := true }], none)
      | none =>
        let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
        if eds.isEmpty then ([], none)
        else (eds, some (if eds.length > 1 then ct " (Eds.)" else ct " (Ed.)"))
  else
    let cs := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    if !cs.isEmpty then (cs, none)
    else if r.apaSection == .ch10_15_social then
      match r.handle.bind (normalizeHandleForRecordAPA? r) with
      | some hn =>
        ([.person { surname := hn, initials := CleanText.empty, isMononym := true }], none)
      | none => ([], none)
    else
      let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
      let allowEds := r.apaSection != .ch10_3_chapter && r.apaSection != .ch10_5_proceedings
      if allowEds && !eds.isEmpty then
        (eds, some (if eds.length > 1 then ct " (Eds.)" else ct " (Ed.)"))
      else if r.apaSection == .ch10_16_webpage ||
              r.apaSection == .ch10_2_reference_work ||
              r.apaSection == .ch10_4_standard then
        match Core.FormatNormalize.optTrimNonBlank r.publisher with
        | some pub =>
          let cleanPub := stripTrailingCommasAndCollapseDots pub
          if cleanPub.isEmpty || isEmptyDelimOnly cleanPub then ([], none)
          else ([.organisation { name := cleanPub }], none)
        | none => ([], none)
      else ([], none)

def soleOrgAuthor (r : APARecord) : Option Organisation :=
  match (effectiveCreators r).1 with
  | [.organisation o] => some (normalizeOrgAPA o)
  | _ => none

/-- APA 7th §9.11 / §9.29 / §9.44: include sub-agency `parentName`, omit publisher if identical to sole org. -/
def publisherSegs (r : APARecord) (pubOpt : Option CleanText) (includeParent : Bool := true) :
    List APASegment :=
  let soleOrg := soleOrgAuthor r
  let soleName := match soleOrg with | some o => o.name | none => CleanText.empty
  let parentOpt : Option CleanText :=
    if !includeParent then none
    else match soleOrg with
      | some o =>
        match o.parentName with
        | some p =>
          let cp := stripTrailingCommasAndCollapseDots p
          if cp.isEmpty || isEmptyDelimOnly cp || sameEntity o.name cp then none else some cp
        | none => none
      | none => none
  let cleanPub : Option CleanText :=
    match pubOpt.bind (fun p => Core.FormatNormalize.optTrimNonBlank (some p)) with
    | some p =>
      let cp := stripTrailingCommasAndCollapseDots p
      if cp.isEmpty || isEmptyDelimOnly cp || sameEntity soleName cp then none else some cp
    | none => none
  let parts : List CleanText :=
    match parentOpt, cleanPub with
    | some par, some pub =>
      if sameEntity par pub then [par] else [par, pub]
    | some par, none => [par]
    | none, some pub => [pub]
    | none, none => []
  if parts.isEmpty then []
  else [.plain (CleanText.append (ct " ") (appendPeriodSafe (CleanText.intercalate (ct "; ") parts)))]

def volumeIssueSegs (vol iss supp : Option CleanText) : List APASegment :=
  let volClean := vol.bind fun v =>
    let c := stripTrailingCommasAndDotsClean (Title.trimCollapseClean v)
    if c.isEmpty || isEmptyDelimOnly c then none else some c
  let issClean := iss.bind fun i =>
    let c := stripTrailingCommasAndDotsClean (Title.trimCollapseClean i)
    if c.isEmpty || isEmptyDelimOnly c then none else some c
  let suppClean := supp.bind formatSupplementAPA?
  let parenContent : Option CleanText :=
    match issClean, suppClean with
    | some i, some s => some (CleanText.concat [i, ct ", ", s])
    | some i, none => some i
    | none, some s => some s
    | none, none => none
  match volClean, parenContent with
  | some v, some p => [.plain (ct ", "), .italic v, .plain (CleanText.concat [ct "(", p, ct ")"])]
  | some v, none => [.plain (ct ", "), .italic v]
  | none, some p => [.plain (CleanText.concat [ct ", (", p, ct ")"])]
  | none, none => []

def journalSourceBlock (r : APARecord) : List APASegment :=
  let journalSeg : List APASegment :=
    match r.containerTitle with
    | some c =>
      let jTxt := renderContainerTitle r.containerPreserveCase c
      if jTxt.isEmpty then [] else [.italic jTxt]
    | none => []
  let volIss := volumeIssueSegs r.volume r.issue r.supplement
  let pagesSeg : List APASegment :=
    match formatJournalLocator r.articleNumber r.locator with
    | some pg => [.plain (CleanText.append (ct ", ") pg)]
    | none => []
  let core := journalSeg ++ volIss ++ pagesSeg
  if core.isEmpty then []
  else appendTerminalPeriodSegs core

def bookChapterSourceBlock (r : APARecord) (containerBrackets : CleanText := CleanText.empty) : List APASegment :=
  let bookTitle : CleanText := match r.containerTitle with
    | some c => renderContainerSentence r.containerPreserveCase c
    | none => CleanText.empty
  let edNames := r.editors.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  let edStr := joinNaturalNamesAPA edNames
  let edLbl := if edNames.length == 1 then ct "Ed." else ct "Eds."
  if bookTitle.isEmpty && edStr.isEmpty then []
  else
    let edSegs : List APASegment :=
      if edStr.isEmpty then []
      else if bookTitle.isEmpty then [.plain (CleanText.concat [edStr, ct " (", edLbl, ct ")"])]
      else [.plain (CleanText.concat [edStr, ct " (", edLbl, ct "), "])]
    let vtOpt := r.volumeTitle.bind fun vt =>
      substantiveText? (renderTextSentence r.volumeTitlePreserveCase vt)
    let titleSegs : List APASegment :=
      if bookTitle.isEmpty then []
      else match vtOpt with
        | some vtTxt =>
          let volSeg := match r.volume.bind formatBookVolume? with
            | some v => CleanText.concat [v, ct ". ", vtTxt]
            | none => vtTxt
          let sep := match bookTitle.chars.getLast? with
            | some ':' | some '?' | some '!' => ct " "
            | _ => ct ": "
          [.italic (CleanText.concat [bookTitle, sep, volSeg])]
        | none => [.italic bookTitle]
    let volPart := if vtOpt.isSome then none else r.volume.bind formatBookVolume?
    let edPart := r.edition.bind formatEditionAPA?
    let verPart := r.version.bind formatVersionAPA?
    let artPart := r.articleNumber.bind formatArticleNumber?
    let pagePart := formatBookLocator r.locator
    let idParts := [edPart, volPart, verPart, artPart, pagePart].filterMap id
    let parenSeg : List APASegment :=
      if idParts.isEmpty then []
      else [.plain (CleanText.concat [ct " (", CleanText.intercalate (ct ", ") idParts, ct ")"])]
    let brSeg : List APASegment :=
      if containerBrackets.isEmpty then [] else [.plain containerBrackets]
    titleWithSuffixSegs ([.plain (ct "In ")] ++ edSegs ++ titleSegs) (parenSeg ++ brSeg)

def formatAuthorDateHead (r : APARecord) (suffix : Option Char)
    (titleSegs : List APASegment) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.formatRefDate r.apaSection r.date suffix r.isOngoing, ct ")."]
  let (cs, explicitRole) := effectiveCreators r
  let names := cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty)
  let base := joinRefAuthorsWithEtAl r.hasEtAl names
  let authors :=
    if base.isEmpty then CleanText.empty
    else match explicitRole with
      | some roleSuf => CleanText.append base roleSuf
      | none => match leadRoleSuffixAPA cs with
        | some roleSuf => CleanText.append base roleSuf
        | none => base
  if authors.isEmpty then
    if titleSegs.isEmpty then [.plain dateParen]
    else titleSegs ++ [.plain (CleanText.append (ct " ") dateParen)]
  else
    let authTerm := appendPeriodSafe authors
    if titleSegs.isEmpty then
      [.plain (CleanText.concat [authTerm, ct " ", dateParen])]
    else
      [.plain (CleanText.concat [authTerm, ct " ", dateParen, ct " "])] ++ titleSegs

def isStandaloneWorkRecord (r : APARecord) : Bool :=
  match r.apaSection with
  | .ch10_2_reference_work | .ch10_13_music | .ch09_other => r.containerTitle.isNone
  | sec => sec.isStandaloneWork

/-- APA 7th §8.14: shorten no-author title by splitting before `:` and taking first 4 words if > 5 words. -/
def shortenNoAuthorTitle (wt : WorkTitle) : WorkTitle :=
  let beforeColon := wt.tokens.takeWhile fun tok =>
    match tok with
    | .punct p => p.chars != [':']
    | _ => true
  let base := if Title.hasSubstantiveToken beforeColon then beforeColon else wt.tokens
  let wordCount := base.foldl (fun acc tok => match tok with | .punct _ => acc | _ => acc + 1) 0
  if wordCount <= 5 then { tokens := base }
  else
    let rec takeWords (rem : Nat) : List TitleToken → List TitleToken
      | [] => []
      | tok :: rest =>
        match tok with
        | .punct p =>
          if rem == 0 then []
          else .punct p :: takeWords rem rest
        | wordTok =>
          if rem == 0 then []
          else wordTok :: takeWords (rem - 1) rest
    { tokens := takeWords 4 base }

def translatorsParenSeg (r : APARecord) : List APASegment :=
  let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  if names.isEmpty then []
  else [.plain (CleanText.concat [ct " (", joinNaturalNamesAPA names, ct ", Trans.)"])]

end FormatMeta

end CampCite.APA7
