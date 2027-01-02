import CampCite.Core
import CampCite.IEEE.Section

namespace CampCite.IEEE

open CampCite.Core

structure IEEEDocIndex where
  recordTree : BST IEEERecord
  dupTree : BST RecordId
  numberTree : BST (RecordId × Nat)
  orderedBibliography : List (Nat × IEEERecord)

namespace IEEEDocIndex

def lookupRecord (idx : IEEEDocIndex) (rid : RecordId) : Option IEEERecord :=
  bstFind (fun k (r : IEEERecord) => cmpCharList k.chars r.id.chars) rid idx.recordTree

def isDuplicateId (idx : IEEEDocIndex) (rid : RecordId) : Bool :=
  (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid idx.dupTree).isSome

def lookupNumber (idx : IEEEDocIndex) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid idx.numberTree).map Prod.snd

end IEEEDocIndex

private def splitUniqueAndDupAux (cur : IEEERecord) (curIsDup : Bool)
    (revUniq : List IEEERecord) (revDup : List RecordId) :
    List IEEERecord → List IEEERecord × List RecordId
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

def splitUniqueAndDup (sorted : List IEEERecord) : List IEEERecord × List RecordId :=
  match sorted with
  | [] => ([], [])
  | r :: rest => splitUniqueAndDupAux r false [] [] rest

private def collectClusterOccs (lookup : RecordId → Option IEEERecord)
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

private def dedupFirstByKeyAux (prev : RecordId × Nat) (revAcc : List (RecordId × Nat)) :
    List (RecordId × Nat) → List (RecordId × Nat)
  | [] => (prev :: revAcc).reverse
  | cur :: rest =>
    if cur.1 == prev.1 then
      dedupFirstByKeyAux prev revAcc rest
    else
      dedupFirstByKeyAux cur (prev :: revAcc) rest

def dedupFirstByKey (sorted : List (RecordId × Nat)) : List (RecordId × Nat) :=
  match sorted with
  | [] => []
  | first :: rest => dedupFirstByKeyAux first [] rest

private def assignNumbersFrom (k : Nat) : List IEEERecord → List (Nat × IEEERecord)
  | [] => []
  | r :: rest => (k, r) :: assignNumbersFrom (k + 1) rest

def buildIEEEDocIndex (doc : IEEEDocument) : IEEEDocIndex :=
  let sortedRecs := mergeSort (fun (a b : IEEERecord) => cmpCharList a.id.chars b.id.chars) doc.records
  let (uniqueRecs, dupIds) := splitUniqueAndDup sortedRecs
  let recordTree := bstOfSorted uniqueRecs
  let dupTree := bstOfSorted dupIds
  let lookupRec (rid : RecordId) : Option IEEERecord :=
    bstFind (fun k (r : IEEERecord) => cmpCharList k.chars r.id.chars) rid recordTree
  let isDup (rid : RecordId) : Bool :=
    (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid dupTree).isSome
  let rawOccs := collectClusterOccs lookupRec doc.clusters
  let occsById := mergeSort
    (fun (a b : RecordId × Nat) => lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2))
    rawOccs
  let firstOccs := dedupFirstByKey occsById
  let citedOrder := mergeSort (fun (a b : RecordId × Nat) => cmpNat a.2 b.2) firstOccs
  let citedIds := citedOrder.map Prod.fst
  let citedIdTree := bstOfSorted (mergeSort (fun (a b : RecordId) => cmpCharList a.chars b.chars) citedIds)
  let isCited (rid : RecordId) : Bool :=
    (bstFind (fun k (d : RecordId) => cmpCharList k.chars d.chars) rid citedIdTree).isSome
  let citedRecords := citedIds.filterMap lookupRec
  let uncitedRecords := doc.records.filter (fun r => !isDup r.id && !isCited r.id)
  let ordered := assignNumbersFrom 1 (citedRecords ++ uncitedRecords)
  let numPairs := ordered.map (fun (k, r) => (r.id, k))
  let sortedNumPairs := mergeSort (fun (a b : RecordId × Nat) => cmpCharList a.1.chars b.1.chars) numPairs
  { recordTree := recordTree
    dupTree := dupTree
    numberTree := bstOfSorted sortedNumPairs
    orderedBibliography := ordered }

end CampCite.IEEE
