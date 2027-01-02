import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecI_Numbering

namespace CampCite.IEEE.InText

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatCommon

private structure IndexedItem where
  origIdx : Nat
  numOpt : Option Nat
  item : CitationItem
  prefixNorm : Option CleanText
  locNorm : Option CleanText
  suffixNorm : Option CleanText

private def optCleanChars : Option CleanText → List Char
  | none => []
  | some t => t.chars

private def cmpOptClean (a b : Option CleanText) : Ordering :=
  match a, b with
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some x, some y => cmpCharList x.chars y.chars

private def cmpDedupKey (a b : IndexedItem) : Ordering :=
  lexOrd (cmpOptNat a.numOpt b.numOpt)
    (lexOrd (cmpCharList a.item.recordId.chars b.item.recordId.chars)
      (lexOrd (cmpOptClean a.prefixNorm b.prefixNorm)
        (lexOrd (cmpOptClean a.locNorm b.locNorm)
          (cmpOptClean a.suffixNorm b.suffixNorm))))

private def sameDedupKey (a b : IndexedItem) : Bool :=
  cmpDedupKey a b == .eq

private def dedupSortedItemsAux (prev : IndexedItem) (revAcc : List IndexedItem) :
    List IndexedItem → List IndexedItem
  | [] => (prev :: revAcc).reverse
  | cur :: rest =>
    if sameDedupKey prev cur then dedupSortedItemsAux prev revAcc rest
    else dedupSortedItemsAux cur (prev :: revAcc) rest

private def indexItems (idx : IEEEDocIndex) : Nat → List CitationItem → List IndexedItem
  | _, [] => []
  | i, it :: rest =>
    let entry : IndexedItem :=
      { origIdx := i
        numOpt := idx.lookupNumber it.recordId
        item := it
        prefixNorm := Core.FormatNormalize.optTrimNonBlank it.prefixText
        locNorm := formatOptIEEELocator it.locator
        suffixNorm := Core.FormatNormalize.optTrimNonBlank it.suffixText }
    entry :: indexItems idx (i + 1) rest

private def prepareClusterItems (idx : IEEEDocIndex) (items : List CitationItem) :
    List IndexedItem :=
  let indexed := indexItems idx 0 items
  let sortedForDedup := mergeSort
    (fun a b => lexOrd (cmpDedupKey a b) (cmpNat a.origIdx b.origIdx))
    indexed
  let deduped := match sortedForDedup with
    | [] => []
    | first :: rest => dedupSortedItemsAux first [] rest
  mergeSort (fun a b => lexOrd (cmpOptNat a.numOpt b.numOpt) (cmpNat a.origIdx b.origIdx)) deduped

private def formatBracketText (entry : IndexedItem) : CleanText :=
  let numTxt := match entry.numOpt with
    | some n => CleanText.ofNat n
    | none => ct "?"
  let withPref := match entry.prefixNorm with
    | none => numTxt
    | some p => concatCleanLinear [p, ct " ", numTxt]
  let withLoc := match entry.locNorm with
    | none => withPref
    | some l => concatCleanLinear [withPref, ct ", ", l]
  let withSuf := match entry.suffixNorm with
    | none => withLoc
    | some s => concatCleanLinear [withLoc, ct ", ", s]
  concatCleanLinear [ct "[", withSuf, ct "]"]

private def narrativeLeadSegments (r : IEEERecord) : List IEEESegment :=
  let nr := FormatNormalize.normalizeRecord r
  let names :=
    let authNames := nr.creators.map contributorNarrativeName |>.filter (fun n => !n.isEmpty)
    if !authNames.isEmpty then authNames
    else nr.editors.map contributorNarrativeName |>.filter (fun n => !n.isEmpty)
  match names with
  | [a] =>
    if nr.hasEtAl then [.plain (CleanText.append a (ct " et al."))]
    else [.plain a]
  | [a, b] =>
    if nr.hasEtAl then [.plain (CleanText.append a (ct " et al."))]
    else [.plain (concatCleanLinear [a, ct " and ", b])]
  | first :: _ :: _ :: _ =>
    [.plain (CleanText.append first (ct " et al."))]
  | [] =>
    if nr.ieeeSection == .secII_H_case then
      let caseTitle := renderTitleCaseIEEE nr.titlePreserveCase nr.title
      if !caseTitle.isEmpty then [.italic caseTitle]
      else []
    else
      let titleOpt := nr.shortTitle.map (renderTitleCaseIEEE nr.titlePreserveCase)
        |>.bind (fun t => if t.isEmpty then none else some t)
      let fallback := match titleOpt with
        | some t => t
        | none => renderTitleCaseIEEE nr.titlePreserveCase nr.title
      if fallback.isEmpty then [] else [.plain fallback]

private def renderNarrativeItem (idx : IEEEDocIndex) (entry : IndexedItem) : List IEEESegment :=
  let bracket := formatBracketText entry
  if entry.item.suppressAuthor then [.plain bracket]
  else
    match idx.lookupRecord entry.item.recordId with
    | none => [.plain bracket]
    | some r =>
      let lead := narrativeLeadSegments r
      if lead.isEmpty then [.plain bracket]
      else appendSpaceSegs lead [.plain bracket]

private def joinNarrativeItems : List (List IEEESegment) → List IEEESegment
  | [] => []
  | [x] => x
  | [x, y] => x ++ [.plain (ct " and ")] ++ y
  | items =>
    match items.reverse with
    | [] => []
    | [x] => x
    | last :: revInit =>
      let rec joinCommas : List (List IEEESegment) → List IEEESegment
        | [] => []
        | [a] => a
        | a :: rest => a ++ [.plain (ct ", ")] ++ joinCommas rest
      joinCommas revInit.reverse ++ [.plain (ct ", and ")] ++ last

def renderClusterWithIndex (idx : IEEEDocIndex) (c : CitationCluster) : RenderedCluster :=
  let prepared := prepareClusterItems idx c.items
  let segs : List IEEESegment :=
    match c.mode with
    | .narrative =>
      joinNarrativeItems (prepared.map (renderNarrativeItem idx))
    | .parenthetical | .quote =>
      let brackets := prepared.map formatBracketText
      if brackets.isEmpty then []
      else [.plain (intercalateCleanLinear (ct ", ") brackets)]
  { id := c.id, content := renderSegments segs }

def renderClustersWithIndex (idx : IEEEDocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  clusters.map (renderClusterWithIndex idx)

end CampCite.IEEE.InText
