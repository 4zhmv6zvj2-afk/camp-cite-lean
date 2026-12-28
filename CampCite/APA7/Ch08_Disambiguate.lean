import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch11_Legal
import CampCite.APA7.Ch09_Sort

namespace CampCite.APA7

open CampCite.Core

def includeInBibliography (r : APARecord) : Bool :=
  !r.inTextOnly && !r.apaSection.isUnsupported

def normalizedCreators (r : APARecord) : List Contributor :=
  (FormatMeta.effectiveCreators r).1

def leadPerson? (r : APARecord) : Option Person :=
  match normalizedCreators r with
  | .person p :: _ =>
    if p.isMononym || p.isStaticOrder then none else some p
  | _ => none

def personInTextNameAPA (withInit : Bool) (p : Person) : CleanText :=
  let p' := Core.FormatNormalize.normalizePerson p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    if p'.initials.isEmpty then p'.surname
    else if p'.surname.isEmpty then p'.initials
    else CleanText.concat [p'.surname, ct " ", p'.initials]
  else
    personInTextName withInit p'

def contributorInTextNameAPA (withInit : Bool) : Contributor → CleanText
  | .person p => personInTextNameAPA withInit p
  | .organisation o => (Core.FormatNormalize.normalizeOrg o).name

def suffixChar (idx : Nat) : Char :=
  match idx with
  | 0 => 'a' | 1 => 'b' | 2 => 'c' | 3 => 'd' | 4 => 'e' | 5 => 'f'
  | 6 => 'g' | 7 => 'h' | 8 => 'i' | 9 => 'j' | 10 => 'k' | 11 => 'l'
  | 12 => 'm' | 13 => 'n' | 14 => 'o' | 15 => 'p' | 16 => 'q' | 17 => 'r'
  | 18 => 's' | 19 => 't' | 20 => 'u' | 21 => 'v' | 22 => 'w' | 23 => 'x'
  | 24 => 'y' | _ => 'z'

def suffixChar? (idx : Nat) : Option Char :=
  if idx < 26 then some (suffixChar idx) else none

structure APADocIndex where
  recordMap : BST (RecordId × APARecord)
  leadInitSurnames : BST (List Char)
  etAlCountMap : BST (RecordId × Nat)
  suffixMap : BST (RecordId × Option Char)
  sortRankMap : BST (RecordId × Nat)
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

private def buildRecordMap (records : List APARecord) : BST (RecordId × APARecord) :=
  let pairs := records.map fun r => (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def lookupInRecordMap (tree : BST (RecordId × APARecord)) (rid : RecordId) :
    Option APARecord :=
  (bstFind (fun k (e : RecordId × APARecord) => cmpCharList k e.1.chars) rid.chars tree).map Prod.snd

/-- APA 7th §8.20: lead-author initials disambiguate different first authors sharing a surname across ALL years. -/
private def buildLeadInitSurnames (records : List APARecord) : BST (List Char) :=
  let pairs := records.filterMap fun r =>
    if r.apaSection.isUnsupported then none
    else match leadPerson? r with
      | none => none
      | some p => some (foldSortChars p.surname.chars, foldSortChars p.initials.chars)
  let sorted := mergeSort cmpCharListPair pairs
  let rec collect : List (List Char × List Char) → List (List Char)
    | [] | [_] => []
    | (s1, i1) :: (s2, i2) :: rest =>
      let tail := collect ((s2, i2) :: rest)
      if s1 == s2 && i1 != i2 then s1 :: tail else tail
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def needsLeadInitInTree (tree : BST (List Char)) (r : APARecord) : Bool :=
  match leadPerson? r with
  | none => false
  | some p => (bstFind cmpCharList (foldSortChars p.surname.chars) tree).isSome

private structure EtAlItem where
  bucketKey : List Char × List Char
  authorKeys : List (List Char)
  recordId : RecordId

private def authorInTextKeys (withLeadInit : Bool) (cs : List Contributor) : List (List Char) :=
  match cs with
  | [] => []
  | c1 :: rest =>
    foldSortChars (contributorInTextNameAPA withLeadInit c1).chars ::
    rest.map (fun c => foldSortChars (contributorInTextNameAPA false c).chars)

private def commonPrefixLen : List (List Char) → List (List Char) → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a == b then 1 + commonPrefixLen as bs else 0

private def groupSortedByAuthors : List EtAlItem → List (List (List Char) × List RecordId)
  | [] => []
  | x :: xs =>
    let rec go (curKey : List (List Char)) (curIds : List RecordId) :
        List EtAlItem → List (List (List Char) × List RecordId)
      | [] => [(curKey, curIds.reverse)]
      | y :: ys =>
        if y.authorKeys == curKey then go curKey (y.recordId :: curIds) ys
        else (curKey, curIds.reverse) :: go y.authorKeys [y.recordId] ys
    go x.authorKeys [x.recordId] xs

def clampEtAlCount (n rawK : Nat) : Nat :=
  let bounded := min n rawK
  if bounded + 1 >= n then n else bounded

/-- APA 7th §8.18: expand colliding 3+ author works via sorted neighbors; never use `et al.` for 1 author. -/
private def resolveEtAlBucket (grp : List EtAlItem) : List (RecordId × Nat) :=
  let sorted := mergeSort (fun a b => cmpCharListList a.authorKeys b.authorKeys) grp
  let runs := groupSortedByAuthors sorted
  if runs.length <= 1 then
    grp.map fun it => (it.recordId, 1)
  else
    let rec walk (prevOpt : Option (List (List Char))) :
        List (List (List Char) × List RecordId) → List (RecordId × Nat)
      | [] => []
      | (curKeys, rids) :: rest =>
        let nextOpt := rest.head?.map Prod.fst
        let pLen := match prevOpt with | some pk => commonPrefixLen curKeys pk | none => 0
        let nLen := match nextOpt with | some nk => commonPrefixLen curKeys nk | none => 0
        let finalK := clampEtAlCount curKeys.length (max pLen nLen + 1)
        rids.map (fun rid => (rid, finalK)) ++ walk (some curKeys) rest
    walk none runs

private def splitAndResolveEtAl : List EtAlItem → List (RecordId × Nat)
  | [] => []
  | x :: xs =>
    let rec collectRun (bk : List Char × List Char) (acc : List EtAlItem) :
        List EtAlItem → List (RecordId × Nat)
      | [] => resolveEtAlBucket acc.reverse
      | y :: ys =>
        if y.bucketKey == bk then collectRun bk (y :: acc) ys
        else resolveEtAlBucket acc.reverse ++ collectRun y.bucketKey [y] ys
    collectRun x.bucketKey [x] xs

private def buildEtAlCountMap (leadTree : BST (List Char)) (records : List APARecord) :
    BST (RecordId × Nat) :=
  let items : List EtAlItem := records.filterMap fun r =>
    if r.apaSection.isUnsupported || r.inTextOnly then none
    else
      let cs := normalizedCreators r
      if cs.length < 3 then none
      else
        let withInit := needsLeadInitInTree leadTree r
        let keys := authorInTextKeys withInit cs
        match keys with
        | leadKey :: _ =>
          some { bucketKey := (leadKey, FormatDates.dateCollisionKey r.date)
                 authorKeys := keys
                 recordId := r.id }
        | [] => none
  let sorted := mergeSort (fun a b => cmpCharListPair a.bucketKey b.bucketKey) items
  let resolved := splitAndResolveEtAl sorted
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) resolved
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

private def etAlCountInTree (tree : BST (RecordId × Nat)) (r : APARecord) : Nat :=
  let n := (normalizedCreators r).length
  if n < 3 then n
  else
    match bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) r.id.chars tree with
    | some (_, k) => k
    | none => 1

private def flattenKeys (ks : List (List Char)) : List Char :=
  ks.flatMap (fun k => '|' :: k)

private def inTextCreatorCollisionKey (leadTree : BST (List Char))
    (etAlTree : BST (RecordId × Nat)) (r : APARecord) : List Char :=
  if r.apaSection.isLegal then
    ['l', ':'] ++ foldSortChars (Ch11_Legal.legalInTextLabel r).chars
  else
    let cs := normalizedCreators r
    if cs.isEmpty then
      let wt := match r.shortTitle with
        | some st => if st.isEmpty then FormatMeta.shortenNoAuthorTitle r.title else st
        | none => FormatMeta.shortenNoAuthorTitle r.title
      let t := FormatCommon.renderTitleCase wt
      if !t.isEmpty then ['t', ':'] ++ foldTitleSortChars t.chars
      else match r.url with
        | some u => ['u', ':'] ++ foldSortChars u.raw.chars
        | none => match r.doi with
          | some d => ['d', ':'] ++ foldSortChars d.raw.chars
          | none => ['e', ':'] ++ r.id.chars
    else
      let withInit := needsLeadInitInTree leadTree r
      let keys := authorInTextKeys withInit cs
      if cs.length < 3 then
        flattenKeys keys
      else
        let k := etAlCountInTree etAlTree r
        if k >= cs.length then flattenKeys keys
        else flattenKeys (keys.take k) ++ ['|', 'e', 't', 'a', 'l']

private def recordDateCollisionKey (r : APARecord) : List Char :=
  if r.apaSection.isLegal then
    match Ch11_Legal.legalInTextDate r none with
    | some d => d.chars
    | none => []
  else FormatDates.dateCollisionKey r.date

private structure SuffixWorkItem where
  collKey : List Char × List Char
  sortKey : APASortKey
  recordId : RecordId

/-- APA 7th §8.19 / §9.47: assign `a`/`b`/`c` suffixes strictly in alphabetical reference-list order. -/
private def cmpSuffixWorkItem (a b : SuffixWorkItem) : Ordering :=
  lexOrd (cmpCharListPair a.collKey b.collKey)
    (lexOrd (apaCompareKey a.sortKey b.sortKey)
      (cmpCharList a.recordId.chars b.recordId.chars))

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

private def zipWithRank (n : Nat) : List (APASortKey × APARecord) → List (RecordId × Nat)
  | [] => []
  | (_, r) :: rest => (r.id, n) :: zipWithRank (n + 1) rest

private def buildSortRankMap (keyed : List (APASortKey × APARecord)) : BST (RecordId × Nat) :=
  let ordered := mergeSort
    (fun a b => lexOrd (apaCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)) keyed
  let ranked := zipWithRank 0 ordered
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) ranked
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

def buildAPADocIndex (records : List APARecord) : APADocIndex :=
  let recMap := buildRecordMap records
  let leadTree := buildLeadInitSurnames records
  let etAlTree := buildEtAlCountMap leadTree records
  let keyedAll := records.map fun r => (makeAPASortKey r, r)
  let rankTree := buildSortRankMap keyedAll
  let items : List SuffixWorkItem := keyedAll.filterMap fun (sk, r) =>
    if !includeInBibliography r then none
    else some
      { collKey := (inTextCreatorCollisionKey leadTree etAlTree r, recordDateCollisionKey r)
        sortKey := sk
        recordId := r.id }
  let sortedItems := mergeSort cmpSuffixWorkItem items
  let (suffixPairs, overflowIds) := splitAndAssignGroups sortedItems
  let sortedSuffixes := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) suffixPairs
  { recordMap := recMap
    leadInitSurnames := leadTree
    etAlCountMap := etAlTree
    suffixMap := bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sortedSuffixes)
    sortRankMap := rankTree
    overflowGroupIds := overflowIds }

namespace APADocIndex

def lookupRecord (idx : APADocIndex) (rid : RecordId) : Option APARecord :=
  lookupInRecordMap idx.recordMap rid

def needsLeadInitial (idx : APADocIndex) (r : APARecord) : Bool :=
  needsLeadInitInTree idx.leadInitSurnames r

def etAlDisplayCount (idx : APADocIndex) (r : APARecord) : Nat :=
  etAlCountInTree idx.etAlCountMap r

def suffixFor (idx : APADocIndex) (rid : RecordId) : Option Char :=
  match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars) rid.chars idx.suffixMap with
  | some (_, suf) => suf
  | none => none

def sortRankFor (idx : APADocIndex) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) rid.chars idx.sortRankMap).map Prod.snd

end APADocIndex

end CampCite.APA7
