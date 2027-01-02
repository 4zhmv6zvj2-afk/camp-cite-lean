import CampCite.Core
import CampCite.Vancouver.Section

namespace CampCite.Vancouver

open CampCite.Core

structure VancouverDocIndex where
  recordTree : BST VancouverRecord
  dupTree : BST RecordId
  numberTree : BST (RecordId × Nat)
  orderedBibliography : List (Nat × VancouverRecord)

namespace VancouverDocIndex

def lookupRecord (idx : VancouverDocIndex) (rid : RecordId) : Option VancouverRecord :=
  bstFind (fun k (r : VancouverRecord) => cmpCharList k.chars r.id.chars) rid idx.recordTree

def isDuplicateId (idx : VancouverDocIndex) (rid : RecordId) : Bool :=
  (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid idx.dupTree).isSome

def lookupNumber (idx : VancouverDocIndex) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid idx.numberTree).map Prod.snd

end VancouverDocIndex

def isNumberableRecord (r : VancouverRecord) : Bool :=
  !r.vancouverSection.isPersonalComm

def splitUniqueAndDupAux (cur : VancouverRecord) (curIsDup : Bool)
    (revUniq : List VancouverRecord) (revDup : List RecordId) :
    List VancouverRecord → List VancouverRecord × List RecordId
  | [] =>
    let u := if curIsDup then revUniq else cur :: revUniq
    let d := if curIsDup then cur.id :: revDup else revDup
    (u.reverse, d.reverse)
  | r :: rest =>
    if r.id == cur.id then
      splitUniqueAndDupAux cur true revUniq revDup rest
    else
      let u := if curIsDup then revUniq else cur :: revUniq
      let d := if curIsDup then cur.id :: revDup else revDup
      splitUniqueAndDupAux r false u d rest

def splitUniqueAndDup (sorted : List VancouverRecord) : List VancouverRecord × List RecordId :=
  match sorted with
  | [] => ([], [])
  | r :: rest => splitUniqueAndDupAux r false [] [] rest

def collectClusterOccs (lookup : RecordId → Option VancouverRecord)
    (clusters : List CitationCluster) : List (RecordId × Nat) :=
  let rec goItems (pos : Nat) (revAcc : List (RecordId × Nat)) :
      List CitationItem → Nat × List (RecordId × Nat)
    | [] => (pos, revAcc)
    | it :: rest =>
      if (lookup it.recordId).isSome then
        goItems (pos + 1) ((it.recordId, pos) :: revAcc) rest
      else
        goItems pos revAcc rest
  let rec goClusters (pos : Nat) (revAcc : List (RecordId × Nat)) :
      List CitationCluster → List (RecordId × Nat)
    | [] => revAcc.reverse
    | cl :: rest =>
      let (pos', revAcc') := goItems pos revAcc cl.items
      goClusters pos' revAcc' rest
  goClusters 0 [] clusters

def assignNumbersFrom (k : Nat) : List VancouverRecord → List (Nat × VancouverRecord)
  | [] => []
  | r :: rest => (k, r) :: assignNumbersFrom (k + 1) rest

/-- Citation-sequence numbering in O((N+M) log (N+M)); excludes Ch13 personal communications before numbering. -/
def buildVancouverDocIndex (doc : VancouverDocument) : VancouverDocIndex :=
  let sortedRecs := mergeSort (fun (a b : VancouverRecord) => cmpCharList a.id.chars b.id.chars) doc.records
  let (uniqueRecs, dupIds) := splitUniqueAndDup sortedRecs
  let recordTree := bstOfSorted uniqueRecs
  let dupTree := bstOfSorted dupIds
  let lookupRec (rid : RecordId) : Option VancouverRecord :=
    bstFind (fun k (r : VancouverRecord) => cmpCharList k.chars r.id.chars) rid recordTree
  let lookupNumberable (rid : RecordId) : Option VancouverRecord :=
    match lookupRec rid with
    | some r => if isNumberableRecord r then some r else none
    | none => none
  let isDup (rid : RecordId) : Bool :=
    (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid dupTree).isSome
  let rawOccs := collectClusterOccs lookupNumberable doc.clusters
  let occsById := mergeSort
    (fun (a b : RecordId × Nat) => lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2))
    rawOccs
  let firstOccs := Core.dedupFirstByKey Prod.fst occsById
  let citedOrder := mergeSort (fun (a b : RecordId × Nat) => cmpNat a.2 b.2) firstOccs
  let citedIds := citedOrder.map Prod.fst
  let citedIdTree := bstOfSorted (mergeSort (fun (a b : RecordId) => cmpCharList a.chars b.chars) citedIds)
  let isCited (rid : RecordId) : Bool :=
    (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid citedIdTree).isSome
  let citedRecords := citedIds.filterMap lookupNumberable
  let uncitedRecords :=
    doc.records.filter (fun r => !isDup r.id && !isCited r.id && isNumberableRecord r)
  let ordered := assignNumbersFrom 1 (citedRecords ++ uncitedRecords)
  let numPairs := ordered.map (fun (k, r) => (r.id, k))
  let sortedNumPairs := mergeSort (fun (a b : RecordId × Nat) => cmpCharList a.1.chars b.1.chars) numPairs
  { recordTree := recordTree
    dupTree := dupTree
    numberTree := bstOfSorted sortedNumPairs
    orderedBibliography := ordered }

end CampCite.Vancouver
