import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sort
import CampCite.CTR13.Disambiguate

namespace CampCite.CTR13

open CampCite.Core
open CampCite.CTR13.FormatCommon

namespace InText

private abbrev OrgSet := KeySet (List Char)

private def isBlankSegment : RefSegment → Bool
  | .plain t | .italic t => CleanText.isBlank t
  | .doi _ | .url _ | .accessed _ => false

private def isBlankSegments (segs : List RefSegment) : Bool :=
  segs.all isBlankSegment

private def isAttachingPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ';' || c == '.' || c == ':'

private def formatPrefix (pOpt : Option CleanText) : List RefSegment :=
  match pOpt with
  | none => []
  | some p =>
    if CleanText.isBlank p then []
    else if p.chars.getLast?.map isUnicodeWhitespace == some true then [.plain p]
    else [.plain (CleanText.append p (ct " "))]

private def formatSuffix (sOpt : Option CleanText) : List RefSegment :=
  match sOpt with
  | none => []
  | some s =>
    if CleanText.isBlank s then []
    else
      match s.chars.head? with
      | some c =>
        if isAttachingPunct c then [.plain s]
        else [.plain (CleanText.append (ct " ") s)]
      | none => []

private def orgDisplayName (seenOrgs : OrgSet) (o : Organisation) :
    CleanText × OrgSet :=
  let o' := FormatNormalize.normalizeOrg o
  if CleanText.isBlank o'.name then (CleanText.empty, seenOrgs)
  else
    match o'.shortName with
    | some sn =>
      if CleanText.isBlank sn then (o'.name, seenOrgs)
      else
        let key := foldSortChars o'.name.chars
        if seenOrgs.contains cmpCharList key then
          (sn, seenOrgs)
        else
          (CleanText.concat [o'.name, ct " (", sn, ct ")"], seenOrgs.insert cmpCharList key)
    | none => (o'.name, seenOrgs)

private def contributorInTextNameTracked (seenOrgs : OrgSet)
    (withLeadInit : Bool) : Contributor → CleanText × OrgSet
  | .person p => (personInTextName withLeadInit (FormatNormalize.normalizePerson p), seenOrgs)
  | .organisation o => orgDisplayName seenOrgs o

private def formatCreatorsTracked (seenOrgs : OrgSet) (withLeadInit : Bool)
    (cs : List Contributor) : List RefSegment × OrgSet :=
  match cs with
  | [] => ([], seenOrgs)
  | [c] =>
    let (n, seen') := contributorInTextNameTracked seenOrgs withLeadInit c
    ([.plain n], seen')
  | [c1, c2] =>
    let (n1, s1) := contributorInTextNameTracked seenOrgs withLeadInit c1
    let (n2, s2) := contributorInTextNameTracked s1 false c2
    ([.plain (joinNamesAnd [n1, n2])], s2)
  | [c1, c2, c3] =>
    let (n1, s1) := contributorInTextNameTracked seenOrgs withLeadInit c1
    let (n2, s2) := contributorInTextNameTracked s1 false c2
    let (n3, s3) := contributorInTextNameTracked s2 false c3
    ([.plain (joinNamesAnd [n1, n2, n3])], s3)
  | c1 :: _ :: _ :: _ :: _ =>
    let (n1, s1) := contributorInTextNameTracked seenOrgs withLeadInit c1
    ([.plain (CleanText.append n1 (ct " ")), .italic (ct "et al.")], s1)

private def creatorSegmentsTracked (idx : DocIndex) (seenOrgs : OrgSet)
    (r : CTRRecord) : List RefSegment × OrgSet :=
  if r.creators.isEmpty then
    let segs : List RefSegment := match effectiveCreatorlessHeading r with
      | .container c => [.italic c]
      | .title t isPart isNonItalic =>
        if isPart then [.plain (CleanText.concat [ct "'", t, ct "'"])]
        else if isNonItalic then [.plain t]
        else [.italic t]
      | .url u => [.plain u]
      | .none => []
    (segs, seenOrgs)
  else
    let (segs, seen') := formatCreatorsTracked seenOrgs (idx.needsLeadInitial r) r.creators
    if isBlankSegments segs then ([], seenOrgs)
    else (segs, seen')

private def titleEmbedsYear (rec : CTRRecord) (yrSuffix : Option Char) : Bool :=
  if !rec.creators.isEmpty || yrSuffix.isSome then
    false
  else if rec.ctrSection == .g15 then
    match rec.classifyUSLegal with
    | .constitution => rec.date == .noDate
    | .case => false
    | .statute | .regulation =>
      match rec.date with
      | .published d => containsSublist rec.title.renderSentenceCase.chars (toString d.year).toList
      | _ => false
  else if !rec.ctrSection.omitsYearInTextWhenInTitle then
    false
  else
    match rec.date with
    | .published d =>
      let yrChars := (toString d.year).toList
      containsSublist rec.title.renderSentenceCase.chars yrChars
    | _ => false

private def yearWithLocator (ds : DateStatus) (suffix : Option Char)
    (loc : Option Locator) : CleanText :=
  let yr := ds.withSuffix suffix
  match loc with
  | none => yr
  | some l =>
    if !l.isValid then yr
    else CleanText.concat [yr, ct ", ", l.renderInText]

private def citedInTail (idx : DocIndex) (seenOrgs : OrgSet)
    (secId : RecordId) (loc : Option Locator) (withComma : Bool := true) : List RefSegment × OrgSet :=
  let pfx := if withComma then ct ", cited in " else ct "cited in "
  match idx.lookupRecord secId with
  | none => ([.plain (CleanText.concat [pfx, secId])], seenOrgs)
  | some secRec =>
    if secRec.ctrSection.isUnsupported then ([], seenOrgs)
    else
      let secSuffix := idx.suffixFor secRec.id
      let (secCreators, seen') := creatorSegmentsTracked idx seenOrgs secRec
      let secYearLoc := yearWithLocator secRec.date secSuffix loc
      if secCreators.isEmpty then
        ([.plain (CleanText.append pfx secYearLoc)], seen')
      else
        ([.plain pfx] ++ secCreators ++
          [.plain (CleanText.append (ct ", ") secYearLoc)], seen')

private def renderParentheticalItem (idx : DocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List RefSegment × OrgSet :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let (core, seen') : List RefSegment × OrgSet :=
    match idx.lookupRecord item.recordId with
    | none => ([.plain item.recordId], seenOrgs)
    | some rec =>
      if rec.ctrSection.isUnsupported then ([], seenOrgs)
      else
        let yrSuffix := idx.suffixFor rec.id
        match item.secondaryOf with
        | some secId =>
          let (primCreators, s1) :=
            if item.suppressAuthor then ([], seenOrgs)
            else creatorSegmentsTracked idx seenOrgs rec
          let lead :=
            if item.suppressDate then primCreators
            else if primCreators.isEmpty then [.plain (rec.date.withSuffix yrSuffix)]
            else primCreators ++ [.plain (CleanText.append (ct ", ") (rec.date.withSuffix yrSuffix))]
          let (tail, s2) := citedInTail idx s1 secId item.locator (!lead.isEmpty)
          (lead ++ tail, s2)
        | none =>
          let (creators, s1) :=
            if item.suppressAuthor then ([], seenOrgs)
            else creatorSegmentsTracked idx seenOrgs rec
          if item.suppressDate || (!creators.isEmpty && titleEmbedsYear rec yrSuffix) then
            let locSeg := match item.locator with
              | some l => if l.isValid then [.plain l.renderInText] else []
              | none => []
            if creators.isEmpty then (locSeg, s1)
            else if locSeg.isEmpty then (creators, s1)
            else (creators ++ [.plain (ct ", ")] ++ locSeg, s1)
          else
            let yrLoc := yearWithLocator rec.date yrSuffix item.locator
            if creators.isEmpty then ([.plain yrLoc], s1)
            else (creators ++ [.plain (CleanText.append (ct ", ") yrLoc)], s1)
  if core.isEmpty then ([], seen')
  else (pre ++ core ++ suf, seen')

private def renderNarrativeItem (idx : DocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List RefSegment × OrgSet :=
  match idx.lookupRecord item.recordId with
  | none => ([.plain item.recordId], seenOrgs)
  | some rec =>
    if rec.ctrSection.isUnsupported then ([], seenOrgs)
    else
      let yrSuffix := idx.suffixFor rec.id
      let pre := formatPrefix item.prefixText
      let suf := formatSuffix item.suffixText
      let (creators, s1) :=
        if item.suppressAuthor then ([], seenOrgs)
        else creatorSegmentsTracked idx seenOrgs rec
      if item.secondaryOf.isNone && (item.suppressDate || (!creators.isEmpty && titleEmbedsYear rec yrSuffix)) then
        let locPart : List RefSegment := match item.locator with
          | some l => if l.isValid then [.plain l.renderInText] else []
          | none => []
        let inner := pre ++ locPart ++ suf
        if inner.isEmpty then (creators, s1)
        else (creators ++ [.plain (ct " (")] ++ inner ++ [.plain (ct ")")], s1)
      else
        let (inner, s2) : List RefSegment × OrgSet :=
          match item.secondaryOf with
          | some secId =>
            let (tail, s') := citedInTail idx s1 secId item.locator (!item.suppressDate)
            (if item.suppressDate then tail else [.plain (rec.date.withSuffix yrSuffix)] ++ tail, s')
          | none =>
            ([.plain (yearWithLocator rec.date yrSuffix item.locator)], s1)
        let parenPart : List RefSegment :=
          [.plain (ct "(")] ++ pre ++ inner ++ suf ++ [.plain (ct ")")]
        if creators.isEmpty then (parenPart, s2)
        else (creators ++ [.plain (ct " ")] ++ parenPart, s2)

private structure ClusterItemKey where
  found : Bool
  dateRank : Nat × Nat × Nat
  creatorKey : List ContributorSortKey
  suffix : Option Char
  recordIdChars : List Char

private def makeClusterItemKey (idx : DocIndex) (item : CitationItem) : ClusterItemKey :=
  match idx.lookupRecord item.recordId with
  | some r =>
    { found := true
      dateRank := r.date.sortKey
      creatorKey := inTextCreatorSortKey (idx.needsLeadInitial r) r
      suffix := idx.suffixFor r.id
      recordIdChars := r.id.chars }
  | none =>
    { found := false
      dateRank := (0, 0, 0)
      creatorKey := []
      suffix := none
      recordIdChars := item.recordId.chars }

private def cmpClusterItemKey (a b : ClusterItemKey) : Ordering :=
  match a.found, b.found with
  | true, false => .lt
  | false, true => .gt
  | false, false => cmpCharList a.recordIdChars b.recordIdChars
  | true, true =>
    lexOrd (cmpNatTriple a.dateRank b.dateRank)
      (lexOrd (cmpContributorSortKeyList a.creatorKey b.creatorKey)
        (lexOrd (cmpOptChar a.suffix b.suffix)
          (cmpCharList a.recordIdChars b.recordIdChars)))

/-- Section E multi-work cluster ordering: chronological oldest-first, alphabetical within year, suffix `a` before `b`. -/
def compareClusterItem (records : List CTRRecord) (clusters : List CitationCluster)
    (a b : CitationItem) : Ordering :=
  let idx := buildDocIndex records clusters
  cmpClusterItemKey (makeClusterItemKey idx a) (makeClusterItemKey idx b)

def sortClusterItemsWithIndex (idx : DocIndex) (items : List CitationItem) : List CitationItem :=
  let keyed := items.map fun it => (makeClusterItemKey idx it, it)
  (mergeSort (fun a b => cmpClusterItemKey a.1 b.1) keyed).map Prod.snd

def sortClusterItems (records : List CTRRecord) (clusters : List CitationCluster)
    (items : List CitationItem) : List CitationItem :=
  sortClusterItemsWithIndex (buildDocIndex records clusters) items

private def isPlainClusterItem (item : CitationItem) : Bool :=
  item.secondaryOf.isNone &&
  item.locator.isNone &&
  !item.suppressAuthor &&
  !item.suppressDate &&
  (match item.prefixText with | some p => CleanText.isBlank p | none => true) &&
  (match item.suffixText with | some s => CleanText.isBlank s | none => true)

private def sameAuthorIdentity (ra rb : CTRRecord) : Bool :=
  if ra.creators.isEmpty && rb.creators.isEmpty then
    match effectiveCreatorlessHeading ra, effectiveCreatorlessHeading rb with
    | .none, _ | _, .none => false
    | ha, hb => ha == hb
  else
    let ca := ra.creators.filterMap FormatNormalize.normalizeContributor?
    let cb := rb.creators.filterMap FormatNormalize.normalizeContributor?
    !ca.isEmpty && ca == cb

-- CTR 13th p. 29: collapse consecutive same-author items without dropping lead-initial disambiguation.
private def sameAuthorSep? (idx : DocIndex) (prev curr : CitationItem)
    (inCollapsedRun : Bool) : Option CleanText :=
  if !isPlainClusterItem prev || !isPlainClusterItem curr then none
  else
    match idx.lookupRecord prev.recordId, idx.lookupRecord curr.recordId with
    | some ra, some rb =>
      if !sameAuthorIdentity ra rb then none
      else if idx.needsLeadInitial ra != idx.needsLeadInitial rb then none
      else if ra.date.collisionKey == rb.date.collisionKey then
        if inCollapsedRun && idx.suffixFor ra.id != idx.suffixFor rb.id then
          some (ct "; ")
        else none
      else if ra.title.renderSentenceCase == rb.title.renderSentenceCase then some (ct ", ")
      else some (ct "; ")
    | _, _ => none

private def renderParentheticalItems (idx : DocIndex) (seenOrgs : OrgSet) :
    List CitationItem → List RefSegment × OrgSet
  | [] => ([], seenOrgs)
  | [x] => renderParentheticalItem idx seenOrgs x
  | x :: rest =>
    let (headSegs, seen1) := renderParentheticalItem idx seenOrgs x
    let rec go (prev : CitationItem) (inRun : Bool) (seen : OrgSet) :
        List CitationItem → List RefSegment × OrgSet
      | [] => ([], seen)
      | y :: ys =>
        match sameAuthorSep? idx prev y inRun, idx.lookupRecord y.recordId with
        | some sep, some ry =>
          let yr := ry.date.withSuffix (idx.suffixFor ry.id)
          let (tail, seen') := go y true seen ys
          ([.plain (CleanText.append sep yr)] ++ tail, seen')
        | _, _ =>
          let (ySegs, seen1) := renderParentheticalItem idx seen y
          let (tail, seen2) := go y false seen1 ys
          ([.plain (ct "; ")] ++ ySegs ++ tail, seen2)
    let (tailSegs, seen2) := go x false seen1 rest
    (headSegs ++ tailSegs, seen2)

private def joinNarrativeGroups : List (List RefSegment) → List RefSegment
  | [] => []
  | [g] => g
  | [g1, g2] => g1 ++ [.plain (ct " and ")] ++ g2
  | g :: rest =>
    let rec go : List (List RefSegment) → List RefSegment
      | [] => []
      | [last] => [.plain (ct " and ")] ++ last
      | mid :: more => [.plain (ct ", ")] ++ mid ++ go more
    g ++ go rest

private def renderNarrativeItems (idx : DocIndex) (seenOrgs : OrgSet)
    (items : List CitationItem) : List RefSegment × OrgSet :=
  let rec collectGroups (fuel : Nat) (seen : OrgSet) :
      List CitationItem → List (List RefSegment) × OrgSet
    | [] => ([], seen)
    | [x] =>
      let (s, seen') := renderNarrativeItem idx seen x
      ([s], seen')
    | x :: xs =>
      match fuel with
      | 0 => ([], seen)
      | fuel' + 1 =>
        if !isPlainClusterItem x then
          let (s1, seen1) := renderNarrativeItem idx seen x
          let (rest, seen2) := collectGroups fuel' seen1 xs
          (s1 :: rest, seen2)
        else
          match idx.lookupRecord x.recordId with
          | none =>
            let (s1, seen1) := renderNarrativeItem idx seen x
            let (rest, seen2) := collectGroups fuel' seen1 xs
            (s1 :: rest, seen2)
          | some rx =>
            let rec takeCollapsed (prev : CitationItem) (inRun : Bool) :
                List CitationItem → List (CleanText × CTRRecord) × List CitationItem
              | [] => ([], [])
              | y :: ys =>
                match sameAuthorSep? idx prev y inRun, idx.lookupRecord y.recordId with
                | some sep, some ry =>
                  let (more, rem) := takeCollapsed y true ys
                  ((sep, ry) :: more, rem)
                | _, _ => ([], y :: ys)
            let (extra, rem) := takeCollapsed x false xs
            if extra.isEmpty then
              let (s1, seen1) := renderNarrativeItem idx seen x
              let (rest, seen2) := collectGroups fuel' seen1 xs
              (s1 :: rest, seen2)
            else
              let (creators, seen1) := creatorSegmentsTracked idx seen rx
              let firstYr := rx.date.withSuffix (idx.suffixFor rx.id)
              let tailYrs := extra.map fun (sep, ry) =>
                CleanText.append sep (ry.date.withSuffix (idx.suffixFor ry.id))
              let yrText := CleanText.concat (firstYr :: tailYrs)
              let parenPart : List RefSegment := [.plain (CleanText.concat [ct "(", yrText, ct ")"])]
              let grp :=
                if creators.isEmpty then parenPart
                else creators ++ [.plain (ct " ")] ++ parenPart
              let (rest, seen2) := collectGroups fuel' seen1 rem
              (grp :: rest, seen2)
  let (groups, seen') := collectGroups (items.length + 1) seenOrgs items
  (joinNarrativeGroups groups, seen')

private def isSupportedItem (idx : DocIndex) (item : CitationItem) : Bool :=
  match idx.lookupRecord item.recordId with
  | some rec => !rec.ctrSection.isUnsupported
  | none => true

def renderClusterWithIndex (idx : DocIndex) (seenOrgs : OrgSet)
    (cluster : CitationCluster) : RenderedCluster × OrgSet :=
  let supported := cluster.items.filter (isSupportedItem idx)
  let (segs, seen') : List RefSegment × OrgSet :=
    if supported.isEmpty then ([], seenOrgs)
    else
      let orderedItems :=
        if supported.length <= 1 then supported
        else sortClusterItemsWithIndex idx supported
      match cluster.mode with
      | .narrative => renderNarrativeItems idx seenOrgs orderedItems
      | .parenthetical | .quote =>
        let (inner, s') := renderParentheticalItems idx seenOrgs orderedItems
        if inner.isEmpty then ([], s')
        else ([.plain (ct "(")] ++ inner ++ [.plain (ct ")")], s')
  ({ id := cluster.id, content := renderSegments segs }, seen')

def renderClustersWithIndex (idx : DocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  let rec go (seen : OrgSet) : List CitationCluster → List RenderedCluster
    | [] => []
    | c :: cs =>
      let (rc, seen') := renderClusterWithIndex idx seen c
      rc :: go seen' cs
  go .empty clusters

def renderCluster (records : List CTRRecord) (clusters : List CitationCluster)
    (cluster : CitationCluster) : RenderedCluster :=
  let idx := buildDocIndex records clusters
  (renderClusterWithIndex idx .empty cluster).1

end InText

end CampCite.CTR13
