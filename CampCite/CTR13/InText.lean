import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sort
import CampCite.CTR13.Disambiguate

namespace CampCite.CTR13

open CampCite.Core
open CampCite.CTR13.FormatCommon

namespace InText

private def creatorSegments (records : List CTRRecord) (r : CTRRecord) : List RefSegment :=
  if r.creators.isEmpty then
    if r.title.isEmpty then
      match r.url with
      | some u => [.plain u.raw]
      | none => []
    else
      let titleTxt := r.title.renderSentenceCase
      if r.ctrSection.isPartWork then
        [.plain (CleanText.concat [ct "'", titleTxt, ct "'"])]
      else if r.ctrSection.isNonItalicWork then
        [.plain titleTxt]
      else
        [.italic titleTxt]
  else
    formatInTextCreators (needsLeadInitial records r) r.creators

private def yearWithLocator (ds : DateStatus) (suffix : Option Char)
    (loc : Option Locator) : CleanText :=
  let yr := ds.withSuffix suffix
  match loc with
  | none => yr
  | some l => CleanText.concat [yr, ct ", ", l.renderInText]

private def citedInTail (records : List CTRRecord) (clusters : List CitationCluster)
    (secId : RecordId) (loc : Option Locator) : List RefSegment :=
  match lookupRecord? records secId with
  | none => [.plain (CleanText.concat [ct ", cited in ", secId])]
  | some secRec =>
    let secSuffix := assignYearSuffix records clusters secRec
    let secCreators := creatorSegments records secRec
    let secYearLoc := yearWithLocator secRec.date secSuffix loc
    if secCreators.isEmpty then
      [.plain (CleanText.append (ct ", cited in ") secYearLoc)]
    else
      [.plain (ct ", cited in ")] ++ secCreators ++ [.plain (CleanText.append (ct ", ") secYearLoc)]

private def renderParentheticalItem (records : List CTRRecord) (clusters : List CitationCluster)
    (item : CitationItem) : List RefSegment :=
  let pre : List RefSegment := match item.prefixText with
    | some p => if p.isEmpty then [] else [.plain p]
    | none => []
  let suf : List RefSegment := match item.suffixText with
    | some s => if s.isEmpty then [] else [.plain s]
    | none => []
  let core : List RefSegment :=
    match lookupRecord? records item.recordId with
    | none => [.plain item.recordId]
    | some rec =>
      let yrSuffix := assignYearSuffix records clusters rec
      match item.secondaryOf with
      | some secId =>
        let primCreators := creatorSegments records rec
        let primYear := rec.date.withSuffix yrSuffix
        let lead :=
          if item.suppressAuthor || primCreators.isEmpty then [.plain primYear]
          else primCreators ++ [.plain (CleanText.append (ct ", ") primYear)]
        lead ++ citedInTail records clusters secId item.locator
      | none =>
        let yrLoc := yearWithLocator rec.date yrSuffix item.locator
        let creators := creatorSegments records rec
        if item.suppressAuthor || creators.isEmpty then
          [.plain yrLoc]
        else
          creators ++ [.plain (CleanText.append (ct ", ") yrLoc)]
  pre ++ core ++ suf

private def renderNarrativeItem (records : List CTRRecord) (clusters : List CitationCluster)
    (item : CitationItem) : List RefSegment :=
  match lookupRecord? records item.recordId with
  | none => [.plain item.recordId]
  | some rec =>
    let yrSuffix := assignYearSuffix records clusters rec
    let pre : List RefSegment := match item.prefixText with
      | some p => if p.isEmpty then [] else [.plain p]
      | none => []
    let suf : List RefSegment := match item.suffixText with
      | some s => if s.isEmpty then [] else [.plain s]
      | none => []
    let inner : List RefSegment :=
      match item.secondaryOf with
      | some secId =>
        [.plain (rec.date.withSuffix yrSuffix)] ++ citedInTail records clusters secId item.locator
      | none =>
        [.plain (yearWithLocator rec.date yrSuffix item.locator)]
    let parenPart : List RefSegment :=
      [.plain (ct "(")] ++ pre ++ inner ++ suf ++ [.plain (ct ")")]
    let creators := creatorSegments records rec
    if item.suppressAuthor || creators.isEmpty then
      parenPart
    else
      creators ++ [.plain (ct " ")] ++ parenPart

/-- Section E multi-work cluster ordering: chronological oldest-first, alphabetical within year, suffix `a` before `b`. -/
def compareClusterItem (records : List CTRRecord) (clusters : List CitationCluster)
    (a b : CitationItem) : Ordering :=
  match lookupRecord? records a.recordId, lookupRecord? records b.recordId with
  | some ra, some rb =>
    lexOrd (cmpNatPair ra.date.sortKey rb.date.sortKey)
      (lexOrd (cmpCharList (inTextCreatorKey records ra) (inTextCreatorKey records rb))
        (lexOrd (cmpOptChar (assignYearSuffix records clusters ra) (assignYearSuffix records clusters rb))
          (cmpCharList ra.id.chars rb.id.chars)))
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => cmpCharList a.recordId.chars b.recordId.chars

private def insertClusterItem (records : List CTRRecord) (clusters : List CitationCluster)
    (x : CitationItem) : List CitationItem → List CitationItem
  | [] => [x]
  | y :: ys =>
    match compareClusterItem records clusters x y with
    | .gt => y :: insertClusterItem records clusters x ys
    | _ => x :: y :: ys

def sortClusterItems (records : List CTRRecord) (clusters : List CitationCluster) :
    List CitationItem → List CitationItem
  | [] => []
  | x :: xs => insertClusterItem records clusters x (sortClusterItems records clusters xs)

private def isPlainClusterItem (item : CitationItem) : Bool :=
  item.secondaryOf.isNone &&
  item.locator.isNone &&
  !item.suppressAuthor &&
  (match item.prefixText with | some p => p.isEmpty | none => true) &&
  (match item.suffixText with | some s => s.isEmpty | none => true)

-- CTR 13th p. 29 (PDF p. 56): collapse consecutive same-author different-year parenthetical items.
private def sameAuthorSep? (records : List CTRRecord) (prev curr : CitationItem) :
    Option CleanText :=
  if !isPlainClusterItem prev || !isPlainClusterItem curr then none
  else
    match lookupRecord? records prev.recordId, lookupRecord? records curr.recordId with
    | some ra, some rb =>
      let sameAuthor : Bool :=
        if ra.creators.isEmpty && rb.creators.isEmpty then
          creatorSegments records ra == creatorSegments records rb
        else
          ra.creators == rb.creators
      if ra.date.collisionKey == rb.date.collisionKey then none
      else if !sameAuthor then none
      else if ra.title.renderSentenceCase == rb.title.renderSentenceCase then some (ct ", ")
      else some (ct "; ")
    | _, _ => none

private def renderParentheticalItems (records : List CTRRecord) (clusters : List CitationCluster) :
    List CitationItem → List RefSegment
  | [] => []
  | [x] => renderParentheticalItem records clusters x
  | x :: rest =>
    let rec go (prev : CitationItem) : List CitationItem → List RefSegment
      | [] => []
      | y :: ys =>
        match sameAuthorSep? records prev y, lookupRecord? records y.recordId with
        | some sep, some ry =>
          let yr := ry.date.withSuffix (assignYearSuffix records clusters ry)
          [.plain (CleanText.append sep yr)] ++ go y ys
        | _, _ =>
          [.plain (ct "; ")] ++ renderParentheticalItem records clusters y ++ go y ys
    renderParentheticalItem records clusters x ++ go x rest

def renderCluster (records : List CTRRecord) (clusters : List CitationCluster)
    (cluster : CitationCluster) : RenderedCluster :=
  let orderedItems :=
    if cluster.items.length <= 1 then cluster.items
    else sortClusterItems records clusters cluster.items
  let segs : List RefSegment :=
    match cluster.mode with
    | .narrative =>
      match orderedItems with
      | [single] => renderNarrativeItem records clusters single
      | many =>
        [.plain (ct "(")] ++ renderParentheticalItems records clusters many ++ [.plain (ct ")")]
    | .parenthetical | .quote =>
      [.plain (ct "(")] ++ renderParentheticalItems records clusters orderedItems ++ [.plain (ct ")")]
  { id := cluster.id, content := renderSegments segs }

end InText

end CampCite.CTR13
