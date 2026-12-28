import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sort

namespace CampCite.CTR13

open CampCite.Core

/-- Record-level bibliography inclusion predicate (CTR 13th Section F / G1.12 / G32 / G33.1). -/
def includeInBibliography (r : CTRRecord) : Bool :=
  !r.inTextOnly && !r.ctrSection.isUnsupported

def leadPerson? (r : CTRRecord) : Option Person :=
  match r.creators with
  | .person p :: _ => some p
  | _ => none

/-- Lead-author initial disambiguation across all non-unsupported records (including inTextOnly). -/
def needsLeadInitial (records : List CTRRecord) (r : CTRRecord) : Bool :=
  match leadPerson? r with
  | none => false
  | some p1 =>
    let s1 := foldSortChars p1.surname.chars
    let i1 := foldSortChars p1.initials.chars
    let d1 := r.date.collisionKey
    records.any fun r2 =>
      !r2.ctrSection.isUnsupported &&
      match leadPerson? r2 with
      | none => false
      | some p2 =>
        foldSortChars p2.surname.chars == s1 &&
        r2.date.collisionKey == d1 &&
        foldSortChars p2.initials.chars != i1

def inTextCreatorKeyWith (withInit : Bool) (r : CTRRecord) : List Char :=
  if r.creators.isEmpty then
    match effectiveCreatorlessHeading r with
    | .container c => ['c', ':'] ++ foldTitleSortChars c.chars
    | .title t _ _ => ['t', ':'] ++ foldTitleSortChars t.chars
    | .url u => ['u', ':'] ++ foldSortChars u.chars
    | .none => ['e', ':'] ++ r.id.chars
  else
    let segs := FormatCommon.formatInTextCreators withInit r.creators
    let folded := foldSortChars (FormatCommon.renderSegments segs).plainChars
    if folded.isEmpty then ['b', ':'] ++ r.id.chars
    else folded

def inTextCreatorKey (records : List CTRRecord) (r : CTRRecord) : List Char :=
  inTextCreatorKeyWith (needsLeadInitial records r) r

def collisionKey (records : List CTRRecord) (r : CTRRecord) : List Char × List Char :=
  (inTextCreatorKey records r, r.date.collisionKey)

def suffixChar (idx : Nat) : Char :=
  match idx with
  | 0 => 'a' | 1 => 'b' | 2 => 'c' | 3 => 'd' | 4 => 'e' | 5 => 'f'
  | 6 => 'g' | 7 => 'h' | 8 => 'i' | 9 => 'j' | 10 => 'k' | 11 => 'l'
  | 12 => 'm' | 13 => 'n' | 14 => 'o' | 15 => 'p' | 16 => 'q' | 17 => 'r'
  | 18 => 's' | 19 => 't' | 20 => 'u' | 21 => 'v' | 22 => 'w' | 23 => 'x'
  | 24 => 'y' | _ => 'z'

def suffixChar? (idx : Nat) : Option Char :=
  if idx < 26 then some (suffixChar idx) else none

def cmpOptChar : Option Char → Option Char → Ordering
  | none, none => .eq
  | some _, none => .lt
  | none, some _ => .gt
  | some a, some b => cmpChar a b

def cmpOptNat : Option Nat → Option Nat → Ordering
  | some a, some b => cmpNat a b
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq

/-- Suffix-independent cluster item comparator preserving input order on same-collision-group ties. -/
def compareClusterItemBase (lookup : RecordId → Option CTRRecord)
    (needInit : CTRRecord → Bool) (a b : CitationItem) : Ordering :=
  match lookup a.recordId, lookup b.recordId with
  | some ra, some rb =>
    lexOrd (cmpNatTriple ra.date.sortKey rb.date.sortKey)
      (cmpContributorSortKeyList
        (inTextCreatorSortKey (needInit ra) ra)
        (inTextCreatorSortKey (needInit rb) rb))
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => cmpCharList a.recordId.chars b.recordId.chars

/-- Document-order list of cited record IDs (including secondary `cited in` targets). -/
def citedRecordIds (clusters : List CitationCluster) : List RecordId :=
  clusters.flatMap fun c =>
    c.items.flatMap fun item =>
      match item.secondaryOf with
      | some secId => [item.recordId, secId]
      | none => [item.recordId]

/-- Reading-order list of cited record IDs after chronological + creator cluster sorting. -/
def citedRecordIdsSorted (lookup : RecordId → Option CTRRecord) (needInit : CTRRecord → Bool)
    (clusters : List CitationCluster) : List RecordId :=
  clusters.flatMap fun c =>
    let ordered :=
      if c.items.length <= 1 then c.items
      else mergeSort (compareClusterItemBase lookup needInit) c.items
    ordered.flatMap fun item =>
      match item.secondaryOf with
      | some secId => [item.recordId, secId]
      | none => [item.recordId]

def indexOfId (rid : RecordId) : List RecordId → Option Nat
  | [] => none
  | x :: xs =>
    if x == rid then some 0
    else (indexOfId rid xs).map (fun n => n + 1)

def firstCitedIndex (clusters : List CitationCluster) (rid : RecordId) : Option Nat :=
  indexOfId rid (citedRecordIds clusters)

/-- CTR 13th E.same_year_same_author: first-cited-in-text precedes later-cited; uncited falls back to Section F order. -/
def cmpFirstCited (clusters : List CitationCluster) (r1 r2 : CTRRecord) : Ordering :=
  match firstCitedIndex clusters r1.id, firstCitedIndex clusters r2.id with
  | some i1, some i2 => lexOrd (cmpNat i1 i2) (ctrCompareRecord r1 r2)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => ctrCompareRecord r1 r2

def sortByFirstCited (clusters : List CitationCluster) (rs : List CTRRecord) : List CTRRecord :=
  mergeSort (cmpFirstCited clusters) rs

def sortedIncludedRecords (records : List CTRRecord) : List CTRRecord :=
  sortRecords (records.filter includeInBibliography)

def matchingGroup (records : List CTRRecord) (clusters : List CitationCluster)
    (key : List Char × List Char) : List CTRRecord :=
  sortByFirstCited clusters ((sortedIncludedRecords records).filter (fun r => collisionKey records r == key))

def indexOfRecordId (rid : RecordId) : List CTRRecord → Option Nat
  | [] => none
  | r :: rs =>
    if r.id == rid then some 0
    else (indexOfRecordId rid rs).map (fun n => n + 1)

/-- Spec-level year-suffix assignment (used by algebraic disambiguation proofs). -/
def assignYearSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (r : CTRRecord) : Option Char :=
  if !includeInBibliography r then
    none
  else
    let grp := matchingGroup records clusters (collisionKey records r)
    if grp.length <= 1 then
      none
    else
      match indexOfRecordId r.id grp with
      | some idx => suffixChar? idx
      | none => none

def lookupRecord? (records : List CTRRecord) (rid : RecordId) : Option CTRRecord :=
  records.find? (fun r => r.id == rid)

def suffixForRecordId (records : List CTRRecord) (clusters : List CitationCluster)
    (rid : RecordId) : Option Char :=
  match lookupRecord? records rid with
  | some r => assignYearSuffix records clusters r
  | none => none

/-- Precomputed bibliography sort key ensuring `2024a` precedes `2024b` even for multi-author / `et al.` groups. -/
structure BibSortKey where
  groupCreatorKey : List ContributorSortKey
  dateRank : Nat × Nat × Nat
  suffix : Option Char
  fullSortKey : SortKey
  recordIdChars : List Char
  deriving DecidableEq, Repr

def makeBibSortKey (suffix : Option Char) (r : CTRRecord) : BibSortKey :=
  { groupCreatorKey := bibCreatorGroupKey r
    dateRank := r.date.sortKey
    suffix := suffix
    fullSortKey := makeSortKey r
    recordIdChars := r.id.chars }

def cmpBibSortKey (k1 k2 : BibSortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.groupCreatorKey k2.groupCreatorKey)
    (lexOrd (cmpNatTriple k1.dateRank k2.dateRank)
      (lexOrd (cmpOptChar k1.suffix k2.suffix)
        (lexOrd (ctrCompareKey k1.fullSortKey k2.fullSortKey)
          (cmpCharList k1.recordIdChars k2.recordIdChars))))

def ctrCompareRecordWithSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (r1 r2 : CTRRecord) : Ordering :=
  cmpBibSortKey
    (makeBibSortKey (assignYearSuffix records clusters r1) r1)
    (makeBibSortKey (assignYearSuffix records clusters r2) r2)

def sortRecordsWithSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (rs : List CTRRecord) : List CTRRecord :=
  mergeSort (ctrCompareRecordWithSuffix records clusters) rs

def sortedIncludedWithSuffix (records : List CTRRecord) (clusters : List CitationCluster) :
    List CTRRecord :=
  sortRecordsWithSuffix records clusters (records.filter includeInBibliography)

-- ---------------------------------------------------------------------------
-- O((N + M) log (N + M)) precomputed document index
-- ---------------------------------------------------------------------------

structure DocIndex where
  recordMap : BST (RecordId × CTRRecord)
  leadInitKeys : BST (List Char × List Char)
  firstCitedMap : BST (RecordId × Nat)
  suffixMap : BST (RecordId × Option Char)
  overflowGroupIds : List RecordId

private def dedupFirstByKey {α κ : Type} [BEq κ] (keyOf : α → κ) : List α → List α
  | [] => []
  | x :: xs =>
    let rec go (prev : κ) : List α → List α
      | [] => []
      | y :: ys =>
        let ky := keyOf y
        if ky == prev then go prev ys
        else y :: go ky ys
    x :: go (keyOf x) xs

private def buildRecordMap (records : List CTRRecord) : BST (RecordId × CTRRecord) :=
  let pairs := records.map fun r => (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def lookupInRecordMap (tree : BST (RecordId × CTRRecord)) (rid : RecordId) :
    Option CTRRecord :=
  (bstFind (fun k (e : RecordId × CTRRecord) => cmpCharList k e.1.chars) rid.chars tree).map Prod.snd

private def buildLeadInitKeys (records : List CTRRecord) : BST (List Char × List Char) :=
  let triples := records.filterMap fun r =>
    if r.ctrSection.isUnsupported then none
    else match leadPerson? r with
      | none => none
      | some p => some ((foldSortChars p.surname.chars, r.date.collisionKey), foldSortChars p.initials.chars)
  let sorted := mergeSort (fun a b => lexOrd (cmpCharListPair a.1 b.1) (cmpCharList a.2 b.2)) triples
  let rec collect : List ((List Char × List Char) × List Char) → List (List Char × List Char)
    | [] | [_] => []
    | (k1, i1) :: (k2, i2) :: rest =>
      let tail := collect ((k2, i2) :: rest)
      if k1 == k2 && i1 != i2 then k1 :: tail else tail
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def needsLeadInitInTree (tree : BST (List Char × List Char)) (r : CTRRecord) : Bool :=
  match leadPerson? r with
  | none => false
  | some p =>
    let key := (foldSortChars p.surname.chars, r.date.collisionKey)
    (bstFind cmpCharListPair key tree).isSome

private def zipWithIdx (n : Nat) : List RecordId → List (RecordId × Nat)
  | [] => []
  | x :: xs => (x, n) :: zipWithIdx (n + 1) xs

private def buildFirstCitedMap (recMap : BST (RecordId × CTRRecord))
    (leadTree : BST (List Char × List Char))
    (clusters : List CitationCluster) : BST (RecordId × Nat) :=
  let cited := citedRecordIdsSorted (lookupInRecordMap recMap) (needsLeadInitInTree leadTree) clusters
  let indexed := zipWithIdx 0 cited
  let sorted := mergeSort
    (fun a b => lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2)) indexed
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def firstCitedInTree (tree : BST (RecordId × Nat)) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) rid.chars tree).map Prod.snd

private structure SuffixWorkItem where
  collKey : List Char × List Char
  firstIdx : Option Nat
  sortKey : SortKey
  recordId : RecordId

private def cmpSuffixWorkItem (a b : SuffixWorkItem) : Ordering :=
  lexOrd (cmpCharListPair a.collKey b.collKey)
    (lexOrd (cmpOptNat a.firstIdx b.firstIdx)
      (lexOrd (ctrCompareKey a.sortKey b.sortKey)
        (cmpCharList a.recordId.chars b.recordId.chars)))

private def assignGroupSuffixes (grp : List SuffixWorkItem) :
    List (RecordId × Option Char) × List RecordId :=
  if grp.length <= 1 then
    (grp.map fun it => (it.recordId, none), [])
  else
    let rec go (i : Nat) : List SuffixWorkItem → List (RecordId × Option Char)
      | [] => []
      | it :: rest => (it.recordId, suffixChar? i) :: go (i + 1) rest
    let assigned := go 0 grp
    let overflow := if grp.length > 26 then grp.take 1 |>.map SuffixWorkItem.recordId else []
    (assigned, overflow)

private def splitAndAssignGroups : List SuffixWorkItem →
    List (RecordId × Option Char) × List RecordId
  | [] => ([], [])
  | x :: xs =>
    let rec collectRun (k : List Char × List Char) (acc : List SuffixWorkItem) :
        List SuffixWorkItem → List (RecordId × Option Char) × List RecordId
      | [] => assignGroupSuffixes acc.reverse
      | y :: ys =>
        if y.collKey == k then
          collectRun k (y :: acc) ys
        else
          let (s1, o1) := assignGroupSuffixes acc.reverse
          let (s2, o2) := collectRun y.collKey [y] ys
          (s1 ++ s2, o1 ++ o2)
    collectRun x.collKey [x] xs

def buildDocIndex (records : List CTRRecord) (clusters : List CitationCluster) : DocIndex :=
  let recMap := buildRecordMap records
  let leadTree := buildLeadInitKeys records
  let citedTree := buildFirstCitedMap recMap leadTree clusters
  let included := records.filter includeInBibliography
  let items : List SuffixWorkItem := included.map fun r =>
    let withInit := needsLeadInitInTree leadTree r
    { collKey := (inTextCreatorKeyWith withInit r, r.date.collisionKey)
      firstIdx := firstCitedInTree citedTree r.id
      sortKey := makeSortKey r
      recordId := r.id }
  let sortedItems := mergeSort cmpSuffixWorkItem items
  let (suffixPairs, overflowIds) := splitAndAssignGroups sortedItems
  let sortedSuffixes := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) suffixPairs
  { recordMap := recMap
    leadInitKeys := leadTree
    firstCitedMap := citedTree
    suffixMap := bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sortedSuffixes)
    overflowGroupIds := overflowIds }

namespace DocIndex

def lookupRecord (idx : DocIndex) (rid : RecordId) : Option CTRRecord :=
  lookupInRecordMap idx.recordMap rid

def needsLeadInitial (idx : DocIndex) (r : CTRRecord) : Bool :=
  needsLeadInitInTree idx.leadInitKeys r

def suffixFor (idx : DocIndex) (rid : RecordId) : Option Char :=
  match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars) rid.chars idx.suffixMap with
  | some (_, suf) => suf
  | none => none

end DocIndex

end CampCite.CTR13
