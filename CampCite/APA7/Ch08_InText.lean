import CampCite.Core
import CampCite.APA7.FormatCommon
import CampCite.APA7.Ch08_Disambiguate
import CampCite.APA7.Ch08_InTextItem

namespace CampCite.APA7

open CampCite.Core
open CampCite.APA7.FormatCommon

namespace InText

private structure ClusterItemKey where
  rank : Option Nat
  recordIdChars : List Char

private def makeClusterItemKey (idx : APADocIndex) (item : CitationItem) : ClusterItemKey :=
  { rank := idx.sortRankFor item.recordId, recordIdChars := item.recordId.chars }

private def cmpClusterItemKey (a b : ClusterItemKey) : Ordering :=
  lexOrd (cmpOptNat a.rank b.rank) (cmpCharList a.recordIdChars b.recordIdChars)

/-- APA 7th §8.12: multi-work parenthetical clusters sort alphabetically in reference-list order. -/
def sortClusterItemsWithIndex (idx : APADocIndex) (items : List CitationItem) : List CitationItem :=
  let keyed := items.map fun it => (makeClusterItemKey idx it, it)
  (mergeSort (fun a b => cmpClusterItemKey a.1 b.1) keyed).map Prod.snd

private def hasNoAffixes (item : CitationItem) : Bool :=
  item.secondaryOf.isNone &&
  (match item.prefixText with | some p => CleanText.isBlank p | none => true) &&
  (match item.suffixText with | some s => CleanText.isBlank s | none => true)

private def sameClusterItem (a b : CitationItem) : Bool :=
  a.recordId == b.recordId && a.secondaryOf == b.secondaryOf &&
  a.locator == b.locator && a.suppressAuthor == b.suppressAuthor &&
  a.suppressDate == b.suppressDate &&
  Core.FormatNormalize.optTrimNonBlank a.prefixText == Core.FormatNormalize.optTrimNonBlank b.prefixText &&
  Core.FormatNormalize.optTrimNonBlank a.suffixText == Core.FormatNormalize.optTrimNonBlank b.suffixText

private def dedupSortedClusterItems : List CitationItem → List CitationItem
  | [] => []
  | x :: xs =>
    let rec go (run : List CitationItem) : List CitationItem → List CitationItem
      | [] => run.reverse
      | y :: ys =>
        match run with
        | head :: _ =>
          if head.recordId == y.recordId then
            if run.any (sameClusterItem y) then go run ys
            else go (y :: run) ys
          else run.reverse ++ go [y] ys
        | [] => go [y] ys
    go [x] xs

private def canCollapseSameAuthor (idx : APADocIndex) (prev curr : CitationItem) : Bool :=
  if !hasNoAffixes prev || !hasNoAffixes curr || prev.locator.isSome then false
  else if prev.suppressAuthor != curr.suppressAuthor then false
  else if prev.suppressDate || curr.suppressDate then false
  else
    match idx.lookupRecord prev.recordId, idx.lookupRecord curr.recordId with
    | some ra, some rb =>
      if isExcludedFromIndex ra || isExcludedFromIndex rb || ra.apaSection.isLegal || rb.apaSection.isLegal then false
      else if prev.suppressAuthor then true
      else
        let ca := normalizedCreators ra
        let cb := normalizedCreators rb
        !ca.isEmpty && sameContributorList ca cb && ra.hasEtAl == rb.hasEtAl &&
        idx.needsLeadInitial ra == idx.needsLeadInitial rb &&
        idx.etAlDisplayCount ra == idx.etAlDisplayCount rb
    | _, _ => false

private def renderParentheticalItems (idx : APADocIndex) (seenOrgs : OrgSet) :
    List CitationItem → List APASegment × OrgSet
  | [] => ([], seenOrgs)
  | [x] => renderParentheticalItem idx seenOrgs x
  | x :: rest =>
    let (headSegs, seen1) := renderParentheticalItem idx seenOrgs x
    let rec go (prev : CitationItem) (seen : OrgSet) :
        List CitationItem → List APASegment × OrgSet
      | [] => ([], seen)
      | y :: ys =>
        let collapsedDt :=
          if canCollapseSameAuthor idx prev y then
            (idx.lookupRecord y.recordId).bind (fun ry =>
              dateWithLocatorOpt (recordDateTextOpt idx ry) y.locator)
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

private def joinNarrativeGroups : List (List APASegment) → List APASegment
  | [] => []
  | [g] => g
  | [g1, g2] => g1 ++ [.plain (ct " and ")] ++ g2
  | g :: rest =>
    let rec go : List (List APASegment) → List APASegment
      | [] => []
      | [last] => [.plain (ct ", and ")] ++ last
      | mid :: more => [.plain (ct ", ")] ++ mid ++ go more
    g ++ go rest

private def renderNarrativeItems (idx : APADocIndex) (seenOrgs : OrgSet)
    (items : List CitationItem) : List APASegment × OrgSet :=
  let rec collectGroups (fuel : Nat) (seen : OrgSet) :
      List CitationItem → List (List APASegment) × OrgSet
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
                List CitationItem → List (APARecord × Option Locator) × List CitationItem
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
                else renderCreatorsTracked idx seen false true rx
              let dates := ((rx, x.locator) :: extra).filterMap
                (fun p => dateWithLocatorOpt (recordDateTextOpt idx p.1) p.2)
              let yrText := CleanText.intercalate (ct ", ") dates
              let inner := match cr.narrativeAbbrev with
                | some sn => CleanText.concat [sn, ct ", ", yrText]
                | none => yrText
              let parenPart : List APASegment := [.plain (CleanText.concat [ct "(", inner, ct ")"])]
              let grp := if cr.segs.isEmpty then parenPart else cr.segs ++ [.plain (ct " ")] ++ parenPart
              let (rest, seen2) := collectGroups fuel' seen1 rem
              (grp :: rest, seen2)
  let (groups, seen') := collectGroups (items.length + 1) seenOrgs items
  (joinNarrativeGroups groups, seen')

private def isSupportedItem (idx : APADocIndex) (item : CitationItem) : Bool :=
  match idx.lookupRecord item.recordId with
  | some rec => !rec.apaSection.isUnsupported
  | none => true

def renderClusterWithIndex (idx : APADocIndex) (seenOrgs : OrgSet)
    (cluster : CitationCluster) : RenderedCluster × OrgSet :=
  let supported := cluster.items.filter (isSupportedItem idx)
  let (segs, seen') : List APASegment × OrgSet :=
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

def renderClustersWithIndex (idx : APADocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  let rec go (seen : OrgSet) : List CitationCluster → List RenderedCluster
    | [] => []
    | c :: cs =>
      let (rc, seen') := renderClusterWithIndex idx seen c
      rc :: go seen' cs
  go .empty clusters

end InText

end CampCite.APA7
