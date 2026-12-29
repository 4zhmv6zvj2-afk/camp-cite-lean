import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.UNSW_Sort
import CampCite.HarvardAU.UNSW_Disambiguate

namespace CampCite.HarvardAU

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

namespace InText

private abbrev OrgSet := KeySet (List Char)

private def isAttachingPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ';' || c == '.' || c == ':'

private def formatPrefix (pOpt : Option CleanText) : List UNSWSegment :=
  match pOpt with
  | none => []
  | some p =>
    if CleanText.isBlank p then []
    else if p.chars.getLast?.map isUnicodeWhitespace == some true then [.plain p]
    else [.plain (CleanText.append p (ct " "))]

private def formatSuffix (sOpt : Option CleanText) : List UNSWSegment :=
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

/-- UNSW Harvard 2-3 author join: `&` parenthetical, `and` narrative, NO Oxford comma. -/
private def joinNamesInTextUNSW (parenthetical : Bool) (names : List CleanText) : CleanText :=
  let conj := if parenthetical then ct " & " else ct " and "
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, conj, b]
  | a :: rest =>
    let rec go : List CleanText → CleanText
      | [] => CleanText.empty
      | [last] => CleanText.append conj last
      | mid :: more => CleanText.concat [ct ", ", mid, go more]
    CleanText.append a (go rest)

/-- UNSW group/org abbreviation: first mention full name (NO inline `[Abbr]`), subsequent mentions `shortName`. -/
private def soleOrgDisplay (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (o : Organisation) : CleanText × OrgSet :=
  let o' := normalizeOrgUNSW o
  if o'.name.isEmpty then (CleanText.empty, seenOrgs)
  else
    match o'.shortName with
    | some sn =>
      let nameKey := normalizeOrgKey o'.name
      let snKey := normalizeOrgKey sn
      if snKey.isEmpty || snKey == nameKey || idx.isCollidingOrgShortName sn then
        (o'.name, seenOrgs)
      else if seenOrgs.contains cmpCharList nameKey then
        (sn, seenOrgs)
      else
        (o'.name, seenOrgs.insert cmpCharList nameKey)
    | none => (o'.name, seenOrgs)

private structure CreatorRender where
  segs : List UNSWSegment
  useCommaBeforeYear : Bool := false

private def renderNoAuthorHeading (r : HarvardAURecord) : CreatorRender :=
  let txt := renderNoAuthorTitleText r
  if txt.isEmpty then { segs := [] }
  else if r.harvardSection.isItalicTitleInText then
    { segs := [.italic txt], useCommaBeforeYear := r.harvardSection.isFilm }
  else
    { segs := [.plain (CleanText.concat [ct "'", txt, ct "'"])], useCommaBeforeYear := false }

/-- UNSW in-text creators: 1-3 named in full, 4+ use roman `et al.`, no comma before year except title-led films. -/
private def renderCreatorsTracked (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (parenthetical : Bool) (r : HarvardAURecord) : CreatorRender × OrgSet :=
  let cs := normalizedCreators r
  match cs with
  | [] => (renderNoAuthorHeading r, seenOrgs)
  | [.organisation o] =>
    if r.hasEtAl then
      let nm := (normalizeOrgUNSW o).name
      if nm.isEmpty then ({ segs := [] }, seenOrgs)
      else ({ segs := [.plain (CleanText.append nm (ct " et al."))] }, seenOrgs)
    else
      let (nm, seen') := soleOrgDisplay idx seenOrgs o
      if nm.isEmpty then ({ segs := [] }, seen')
      else ({ segs := [.plain nm] }, seen')
  | c1 :: rest =>
    let withInit := idx.needsLeadInitial r
    if cs.length >= 4 || r.hasEtAl then
      let lead := contributorInTextNameUNSW withInit parenthetical c1
      if lead.isEmpty then ({ segs := [] }, seenOrgs)
      else ({ segs := [.plain (CleanText.append lead (ct " et al."))] }, seenOrgs)
    else
      let lead := contributorInTextNameUNSW withInit parenthetical c1
      let others := rest.map (contributorInTextNameUNSW false parenthetical)
      let allNames := (lead :: others).filter (fun n => !n.isEmpty)
      let joined := joinNamesInTextUNSW parenthetical allNames
      if joined.isEmpty then ({ segs := [] }, seenOrgs)
      else ({ segs := [.plain joined] }, seenOrgs)

private def recordDateText (idx : HarvardAUDocIndex) (r : HarvardAURecord) : CleanText :=
  formatDateWithSuffix (effectiveBibDate r) (idx.suffixFor r.id)

private def dateWithLocator (dateTxt : CleanText) (loc : Option Locator) : CleanText :=
  match formatOptLocatorUNSW loc with
  | some l =>
    if dateTxt.isEmpty then l
    else CleanText.concat [dateTxt, ct ", ", l]
  | none => dateTxt

private def combineCreatorAndTail (cr : CreatorRender) (tail : CleanText) : List UNSWSegment :=
  if tail.isEmpty then cr.segs
  else if cr.segs.isEmpty then [.plain tail]
  else
    let sep := if cr.useCommaBeforeYear then ct ", " else ct " "
    cr.segs ++ [.plain (CleanText.append sep tail)]

/-- UNSW secondary citation tail: roman `, cited in <Secondary Author Year[, locator]>`. -/
private def citedInTail (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (secId : RecordId) (loc : Option Locator) : List UNSWSegment × OrgSet :=
  match idx.lookupRecord secId with
  | none => ([.plain (CleanText.append (ct ", cited in ") secId)], seenOrgs)
  | some secRec =>
    if secRec.harvardSection.isRefused then ([], seenOrgs)
    else
      let (cr, seen') := renderCreatorsTracked idx seenOrgs true secRec
      let yrLoc := dateWithLocator (recordDateText idx secRec) loc
      ([.plain (ct ", cited in ")] ++ combineCreatorAndTail cr yrLoc, seen')

private def renderParentheticalItem (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List UNSWSegment × OrgSet :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let (core, seen') : List UNSWSegment × OrgSet :=
    match idx.lookupRecord item.recordId with
    | none => ([.plain item.recordId], seenOrgs)
    | some rec =>
      if rec.harvardSection.isRefused then ([], seenOrgs)
      else
        let (cr, s1) :=
          if item.suppressAuthor then ({ segs := [] }, seenOrgs)
          else renderCreatorsTracked idx seenOrgs true rec
        let primDate := recordDateText idx rec
        match item.secondaryOf with
        | some secId =>
          let lead := combineCreatorAndTail cr (dateWithLocator primDate item.primaryLocator)
          let (tail, s2) := citedInTail idx s1 secId item.locator
          (lead ++ tail, s2)
        | none =>
          (combineCreatorAndTail cr (dateWithLocator primDate item.locator), s1)
  if core.isEmpty then ([], seen')
  else (pre ++ core ++ suf, seen')

private def renderNarrativeItem (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List UNSWSegment × OrgSet :=
  match idx.lookupRecord item.recordId with
  | none => ([.plain item.recordId], seenOrgs)
  | some rec =>
    if rec.harvardSection.isRefused then ([], seenOrgs)
    else
      let pre := formatPrefix item.prefixText
      let suf := formatSuffix item.suffixText
      let (cr, s1) :=
        if item.suppressAuthor then ({ segs := [] }, seenOrgs)
        else renderCreatorsTracked idx seenOrgs false rec
      let primDate := recordDateText idx rec
      let (inner, s2) : List UNSWSegment × OrgSet :=
        match item.secondaryOf with
        | some secId =>
          let leadTxt := dateWithLocator primDate item.primaryLocator
          let (tail, s') := citedInTail idx s1 secId item.locator
          let leadSeg := if leadTxt.isEmpty then [] else [.plain leadTxt]
          (leadSeg ++ tail, s')
        | none =>
          let t := dateWithLocator primDate item.locator
          if t.isEmpty then ([], s1) else ([.plain t], s1)
      let parenBody := pre ++ inner ++ suf
      if parenBody.isEmpty then (cr.segs, s2)
      else
        let parenPart : List UNSWSegment := [.plain (ct "(")] ++ parenBody ++ [.plain (ct ")")]
        if cr.segs.isEmpty then (parenPart, s2)
        else (cr.segs ++ [.plain (ct " ")] ++ parenPart, s2)

private structure ClusterItemKey where
  rank : Option Nat
  recordIdChars : List Char

private def makeClusterItemKey (idx : HarvardAUDocIndex) (item : CitationItem) : ClusterItemKey :=
  { rank := idx.sortRankFor item.recordId, recordIdChars := item.recordId.chars }

private def cmpClusterItemKey (a b : ClusterItemKey) : Ordering :=
  lexOrd (cmpOptNat a.rank b.rank) (cmpCharList a.recordIdChars b.recordIdChars)

def sortClusterItemsWithIndex (idx : HarvardAUDocIndex) (items : List CitationItem) :
    List CitationItem :=
  let keyed := items.map fun it => (makeClusterItemKey idx it, it)
  (mergeSort (fun a b => cmpClusterItemKey a.1 b.1) keyed).map Prod.snd

private def hasNoAffixes (item : CitationItem) : Bool :=
  item.secondaryOf.isNone &&
  (match item.prefixText with | some p => CleanText.isBlank p | none => true) &&
  (match item.suffixText with | some s => CleanText.isBlank s | none => true)

private def cmpBoolLocal (a b : Bool) : Ordering :=
  match a, b with
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

private def cmpOptCharList : Option (List Char) → Option (List Char) → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpCharList a b

private def locatorTag : Locator → Nat
  | .single _ => 0 | .numericRange _ _ => 1 | .alphaRange _ _ => 2
  | .roman _ => 3 | .list _ => 4 | .articleNumber _ => 5
  | .para _ _ => 6 | .statute _ => 7 | .timestamp _ => 8
  | .actSceneLine _ _ _ => 9 | .custom _ => 10

private def cmpLocator (a b : Locator) : Ordering :=
  match a, b with
  | .single p1, .single p2 => cmpNat p1 p2
  | .numericRange s1 f1, .numericRange s2 f2 => lexOrd (cmpNat s1 s2) (cmpNat f1 f2)
  | .alphaRange s1 f1, .alphaRange s2 f2 => lexOrd (cmpCharList s1.chars s2.chars) (cmpCharList f1.chars f2.chars)
  | .roman v1, .roman v2 => cmpCharList v1.chars v2.chars
  | .list ps1, .list ps2 => cmpCharListList (ps1.map CleanText.chars) (ps2.map CleanText.chars)
  | .articleNumber n1, .articleNumber n2 => cmpCharList n1.chars n2.chars
  | .para s1 f1, .para s2 f2 => lexOrd (cmpNat s1 s2) (cmpOptNat f1 f2)
  | .statute p1, .statute p2 => cmpCharList p1.chars p2.chars
  | .timestamp t1, .timestamp t2 => cmpCharList t1.chars t2.chars
  | .actSceneLine a1 s1 l1, .actSceneLine a2 s2 l2 =>
    lexOrd (cmpCharList a1.chars a2.chars)
      (lexOrd (cmpCharList s1.chars s2.chars) (cmpCharList l1.chars l2.chars))
  | .custom t1, .custom t2 => cmpCharList t1.chars t2.chars
  | x, y => cmpNat (locatorTag x) (locatorTag y)

private def cmpOptLocator : Option Locator → Option Locator → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpLocator a b

private structure NormItemKey where
  recordId : List Char
  secondaryOf : Option (List Char)
  suppressAuthor : Bool
  locator : Option Locator
  primaryLocator : Option Locator
  prefixNorm : Option (List Char)
  suffixNorm : Option (List Char)

private def makeNormItemKey (it : CitationItem) : NormItemKey :=
  { recordId := it.recordId.chars
    secondaryOf := it.secondaryOf.map CleanText.chars
    suppressAuthor := it.suppressAuthor
    locator := it.locator
    primaryLocator := it.primaryLocator
    prefixNorm := (Core.FormatNormalize.optTrimNonBlank it.prefixText).map CleanText.chars
    suffixNorm := (Core.FormatNormalize.optTrimNonBlank it.suffixText).map CleanText.chars }

private def cmpNormItemKey (a b : NormItemKey) : Ordering :=
  lexOrd (cmpCharList a.recordId b.recordId)
    (lexOrd (cmpOptCharList a.secondaryOf b.secondaryOf)
      (lexOrd (cmpBoolLocal a.suppressAuthor b.suppressAuthor)
        (lexOrd (cmpOptLocator a.locator b.locator)
          (lexOrd (cmpOptLocator a.primaryLocator b.primaryLocator)
            (lexOrd (cmpOptCharList a.prefixNorm b.prefixNorm)
              (cmpOptCharList a.suffixNorm b.suffixNorm))))))

private def dedupSortedClusterItems (items : List CitationItem) : List CitationItem :=
  let rec go (seen : KeySet NormItemKey) : List CitationItem → List CitationItem
    | [] => []
    | it :: rest =>
      let k := makeNormItemKey it
      if seen.contains cmpNormItemKey k then go seen rest
      else it :: go (seen.insert cmpNormItemKey k) rest
  go .empty items

private def canCollapseSameAuthor (idx : HarvardAUDocIndex) (prev curr : CitationItem) : Bool :=
  if !hasNoAffixes prev || !hasNoAffixes curr || prev.locator.isSome then false
  else if prev.suppressAuthor != curr.suppressAuthor then false
  else
    match idx.lookupRecord prev.recordId, idx.lookupRecord curr.recordId with
    | some ra, some rb =>
      if isExcludedFromIndex ra || isExcludedFromIndex rb then false
      else if prev.suppressAuthor then true
      else
        let ca := normalizedCreators ra
        let cb := normalizedCreators rb
        !ca.isEmpty && sameContributorList ca cb && ra.hasEtAl == rb.hasEtAl &&
        idx.needsLeadInitial ra == idx.needsLeadInitial rb
    | _, _ => false

private def renderParentheticalItems (idx : HarvardAUDocIndex) (seenOrgs : OrgSet) :
    List CitationItem → List UNSWSegment × OrgSet
  | [] => ([], seenOrgs)
  | [x] => renderParentheticalItem idx seenOrgs x
  | x :: rest =>
    let (headSegs, seen1) := renderParentheticalItem idx seenOrgs x
    let rec go (prev : CitationItem) (seen : OrgSet) :
        List CitationItem → List UNSWSegment × OrgSet
      | [] => ([], seen)
      | y :: ys =>
        let collapsedDt :=
          if canCollapseSameAuthor idx prev y then
            (idx.lookupRecord y.recordId).map (fun ry =>
              dateWithLocator (recordDateText idx ry) y.locator)
          else none
        match collapsedDt with
        | some dt =>
          let (tail, seen') := go y seen ys
          ([.plain (CleanText.append (ct ", ") dt)] ++ tail, seen')
        | none =>
          let (ySegs, seen1) := renderParentheticalItem idx seen y
          let (tail, seen2) := go y seen1 ys
          ([.plain (ct "; ")] ++ ySegs ++ tail, seen2)
    let (tailSegs, seen2) := go x seen1 rest
    (headSegs ++ tailSegs, seen2)

private def joinNarrativeGroups : List (List UNSWSegment) → List UNSWSegment
  | [] => []
  | [g] => g
  | [g1, g2] => g1 ++ [.plain (ct " and ")] ++ g2
  | g :: rest =>
    let rec go : List (List UNSWSegment) → List UNSWSegment
      | [] => []
      | [last] => [.plain (ct " and ")] ++ last
      | mid :: more => [.plain (ct ", ")] ++ mid ++ go more
    g ++ go rest

private def renderNarrativeItems (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (items : List CitationItem) : List UNSWSegment × OrgSet :=
  let rec collectGroups (fuel : Nat) (seen : OrgSet) :
      List CitationItem → List (List UNSWSegment) × OrgSet
    | [] => ([], seen)
    | [x] =>
      let (s, seen') := renderNarrativeItem idx seen x
      ([s], seen')
    | x :: xs =>
      match fuel with
      | 0 => ([], seen)
      | fuel' + 1 =>
        let stepOne :=
          let (s1, seen1) := renderNarrativeItem idx seen x
          let (rest, seen2) := collectGroups fuel' seen1 xs
          (s1 :: rest, seen2)
        if !hasNoAffixes x || x.locator.isSome then stepOne
        else
          match idx.lookupRecord x.recordId with
          | none => stepOne
          | some rx =>
            let rec takeCollapsed (prev : CitationItem) :
                List CitationItem → List (HarvardAURecord × Option Locator) × List CitationItem
              | [] => ([], [])
              | y :: ys =>
                if canCollapseSameAuthor idx prev y then
                  match idx.lookupRecord y.recordId with
                  | some ry =>
                    let (more, rem) := takeCollapsed y ys
                    ((ry, y.locator) :: more, rem)
                  | none => ([], y :: ys)
                else ([], y :: ys)
            let (extra, rem) := takeCollapsed x xs
            if extra.isEmpty then stepOne
            else
              let (cr, seen1) :=
                if x.suppressAuthor then ({ segs := [] }, seen)
                else renderCreatorsTracked idx seen false rx
              let dates := ((rx, x.locator) :: extra).map
                (fun p => dateWithLocator (recordDateText idx p.1) p.2)
              let yrText := CleanText.intercalate (ct ", ") dates
              let parenPart : List UNSWSegment :=
                [.plain (CleanText.concat [ct "(", yrText, ct ")"])]
              let grp :=
                if cr.segs.isEmpty then parenPart else cr.segs ++ [.plain (ct " ")] ++ parenPart
              let (rest, seen2) := collectGroups fuel' seen1 rem
              (grp :: rest, seen2)
  let (groups, seen') := collectGroups (items.length + 1) seenOrgs items
  (joinNarrativeGroups groups, seen')

private def isSupportedItem (idx : HarvardAUDocIndex) (item : CitationItem) : Bool :=
  match idx.lookupRecord item.recordId with
  | some rec => !rec.harvardSection.isRefused
  | none => true

def renderClusterWithIndex (idx : HarvardAUDocIndex) (seenOrgs : OrgSet)
    (cluster : CitationCluster) : RenderedCluster × OrgSet :=
  let supported := cluster.items.filter (isSupportedItem idx)
  let (segs, seen') : List UNSWSegment × OrgSet :=
    if supported.isEmpty then ([], seenOrgs)
    else
      let orderedItems :=
        if supported.length <= 1 then supported
        else dedupSortedClusterItems (sortClusterItemsWithIndex idx supported)
      match cluster.mode with
      | .narrative => renderNarrativeItems idx seenOrgs orderedItems
      | .parenthetical | .quote =>
        let (inner, s') := renderParentheticalItems idx seenOrgs orderedItems
        if inner.isEmpty then ([], s')
        else ([.plain (ct "(")] ++ inner ++ [.plain (ct ")")], s')
  ({ id := cluster.id, content := renderSegments segs }, seen')

def renderClustersWithIndex (idx : HarvardAUDocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  let rec go (seen : OrgSet) : List CitationCluster → List RenderedCluster
    | [] => []
    | c :: cs =>
      let (rc, seen') := renderClusterWithIndex idx seen c
      rc :: go seen' cs
  go .empty clusters

end InText

end CampCite.HarvardAU
