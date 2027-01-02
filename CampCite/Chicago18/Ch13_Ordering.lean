import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames

namespace CampCite.Chicago18

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames

def includeInBibliography (r : Chicago18Record) : Bool :=
  !r.chicagoSection.isUnsupported && !r.isNoteOrTextOnly

/-- Local full-name alphabetical sort key using `Person.givenName` with fallback to `Person.initials`. -/
def chicagoContributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let p' := normalizePersonChicago p
    if p'.isMononym then
      { primary := foldSortChars p'.surname.chars, secondary := [], tertiary := [] }
    else if p'.isStaticOrder then
      { primary := foldSortChars (personNormalOrder p').chars, secondary := [], tertiary := [] }
    else
      let partKey := match p'.particle with
        | none => []
        | some part => foldSortChars part.chars
      { primary := foldSortChars p'.surname.chars
        secondary := foldSortChars (personGivenOrInitials p').chars
        tertiary := partKey }
  | .organisation o =>
    { primary := foldTitleSortChars (normalizeOrgChicago o).name.chars
      secondary := []
      tertiary := [] }

structure ChicagoDateSortKey where
  group : Nat
  year : Nat
  month : Nat
  day : Nat
  endYear : Nat
  deriving DecidableEq, Repr

/-- Chronological date key: dated (oldest first) < forthcoming/in press < undated (`n.d.`). -/
def chicagoDateSortKey : DateStatus → ChicagoDateSortKey
  | .published d | .advanceOnline d =>
    { group := 0
      year := d.year
      month := d.month.getD 0
      day := d.day.getD 0
      endYear := d.endYear.getD 0 }
  | .inPress => { group := 1, year := 0, month := 0, day := 0, endYear := 0 }
  | .forthcoming => { group := 1, year := 1, month := 0, day := 0, endYear := 0 }
  | .noDate => { group := 2, year := 0, month := 0, day := 0, endYear := 0 }

def cmpChicagoDateSortKey (a b : ChicagoDateSortKey) : Ordering :=
  lexOrd (cmpNat a.group b.group)
    (lexOrd (cmpNat a.year b.year)
      (lexOrd (cmpNat a.month b.month)
        (lexOrd (cmpNat a.day b.day) (cmpNat a.endYear b.endYear))))

def recordTitleSortChars (r : Chicago18Record) : List Char :=
  let t :=
    if r.chicagoSection == .ch14_legal_case then
      renderCaseTitleChicago r.titlePreserveCase r.title
    else
      renderTitleCaseChicago r.titlePreserveCase r.title
  if !t.isEmpty then foldTitleSortChars t.chars
  else match r.containerTitle with
    | some ct => foldTitleSortChars ct.text.chars
    | none => match r.legalCitation with
      | some lc => foldTitleSortChars lc.chars
      | none => match r.url with
        | some u => foldSortChars u.raw.chars
        | none => []

structure ChicagoSortKey where
  creatorKeys : List ContributorSortKey
  dateKey : ChicagoDateSortKey
  titleKey : List Char
  deriving DecidableEq, Repr

def makeChicagoSortKey (r : Chicago18Record) : ChicagoSortKey :=
  let (leadCs, _) := effectiveLeadContributors r
  let tChars := recordTitleSortChars r
  let cKeys :=
    if leadCs.isEmpty then [{ primary := tChars, secondary := [], tertiary := [] }]
    else leadCs.map chicagoContributorSortKey
  { creatorKeys := cKeys
    dateKey := chicagoDateSortKey r.date
    titleKey := tChars }

def chicagoCompareKey (k1 k2 : ChicagoSortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpChicagoDateSortKey k1.dateKey k2.dateKey)
      (cmpCharList k1.titleKey k2.titleKey))

def chicagoCompareKeyed (a b : ChicagoSortKey × Chicago18Record) : Ordering :=
  lexOrd (chicagoCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)

def chicagoCompareRecord (r1 r2 : Chicago18Record) : Ordering :=
  chicagoCompareKeyed (makeChicagoSortKey r1, r1) (makeChicagoSortKey r2, r2)

/-- Schwartzian transform: precompute each record's `ChicagoSortKey` once before `mergeSort`. -/
def sortRecords (rs : List Chicago18Record) : List Chicago18Record :=
  let keyed := rs.map fun r => (makeChicagoSortKey r, r)
  (mergeSort chicagoCompareKeyed keyed).map Prod.snd

structure ChicagoDocIndex where
  system : ChicagoSystem
  recordMap : BST (RecordId × Chicago18Record)
  duplicateIds : BST (List Char)
  suffixMap : BST (RecordId × Option Char)
  sortRankMap : BST (RecordId × Nat)
  overflowGroupIds : List RecordId

def buildDuplicateIds (records : List Chicago18Record) : BST (List Char) :=
  let sorted := mergeSort cmpCharList (records.map (fun r => r.id.chars))
  bstOfSorted (dedupFirstByKey id (collectAdjacentDups sorted))

def isDupInTree (dupTree : BST (List Char)) (rid : RecordId) : Bool :=
  (bstFind cmpCharList rid.chars dupTree).isSome

def buildRecordMap (dupTree : BST (List Char)) (records : List Chicago18Record) :
    BST (RecordId × Chicago18Record) :=
  let pairs := records.filterMap fun r =>
    if isDupInTree dupTree r.id then none else some (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def zipWithRank (n : Nat) : List (ChicagoSortKey × Chicago18Record) → List (RecordId × Nat)
  | [] => []
  | (_, r) :: rest => (r.id, n) :: zipWithRank (n + 1) rest

private def buildSortRankMap (dupTree : BST (List Char))
    (keyed : List (ChicagoSortKey × Chicago18Record)) : BST (RecordId × Nat) :=
  let uniqueKeyed := keyed.filter (fun p => !isDupInTree dupTree p.2.id)
  let ordered := mergeSort
    (fun a b => lexOrd (chicagoCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)) uniqueKeyed
  let ranked := zipWithRank 0 ordered
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) ranked
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

def adCreatorCollisionChars (r : Chicago18Record) : List Char :=
  let (leadCs, _) := effectiveLeadContributors r
  let shortTxt := formatShortAuthors r.hasEtAl leadCs
  if !shortTxt.isEmpty then foldSortChars shortTxt.chars
  else recordTitleSortChars r

def adDateCollisionChars (r : Chicago18Record) : List Char :=
  foldSortChars (formatYearStatusChicago r.date none).chars

def adCollisionKey (r : Chicago18Record) : List Char × List Char :=
  (adCreatorCollisionChars r, adDateCollisionChars r)

structure ChicagoSuffixItem where
  collKey : List Char × List Char
  sortKey : ChicagoSortKey
  recordId : RecordId

def cmpChicagoSuffixItem (a b : ChicagoSuffixItem) : Ordering :=
  lexOrd (cmpCharListPair a.collKey b.collKey)
    (lexOrd (chicagoCompareKey a.sortKey b.sortKey)
      (cmpCharList a.recordId.chars b.recordId.chars))

def buildAdSuffixItems (dupTree : BST (List Char))
    (keyedAll : List (ChicagoSortKey × Chicago18Record)) : List ChicagoSuffixItem :=
  keyedAll.filterMap fun (sk, r) =>
    if !includeInBibliography r || isDupInTree dupTree r.id then none
    else some
      { collKey := adCollisionKey r
        sortKey := sk
        recordId := r.id }

/-- CMOS 18th §13.106: compute `a`/`b`/`c` year suffixes ONLY for Author-Date (`chicago_ad`), never Notes & Bibliography (`chicago_nb`). -/
def buildChicagoDocIndex (sys : ChicagoSystem) (records : List Chicago18Record) : ChicagoDocIndex :=
  let normRecs := records.map FormatNormalize.normalizeRecord
  let dupTree := buildDuplicateIds normRecs
  let recMap := buildRecordMap dupTree normRecs
  let keyedAll := normRecs.map fun r => (makeChicagoSortKey r, r)
  let rankTree := buildSortRankMap dupTree keyedAll
  let (suffixTree, overflowIds) :=
    match sys with
    | .notesBib => (BST.leaf, [])
    | .authorDate =>
      let items := buildAdSuffixItems dupTree keyedAll
      let sortedItems := mergeSort cmpChicagoSuffixItem items
      buildSuffixMapBy ChicagoSuffixItem.collKey ChicagoSuffixItem.recordId sortedItems
  { system := sys
    recordMap := recMap
    duplicateIds := dupTree
    suffixMap := suffixTree
    sortRankMap := rankTree
    overflowGroupIds := overflowIds }

namespace ChicagoDocIndex

def lookupRecord (idx : ChicagoDocIndex) (rid : RecordId) : Option Chicago18Record :=
  (bstFind (fun k (e : RecordId × Chicago18Record) => cmpCharList k e.1.chars) rid.chars idx.recordMap).map Prod.snd

def isDuplicateId (idx : ChicagoDocIndex) (rid : RecordId) : Bool :=
  isDupInTree idx.duplicateIds rid

def suffixFor (idx : ChicagoDocIndex) (rid : RecordId) : Option Char :=
  match idx.system with
  | .notesBib => none
  | .authorDate =>
    match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars) rid.chars idx.suffixMap with
    | some (_, suf) => suf
    | none => none

def sortRankFor (idx : ChicagoDocIndex) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) rid.chars idx.sortRankMap).map Prod.snd

theorem notesBib_suffixFor_none (records : List Chicago18Record) (rid : RecordId) :
    (buildChicagoDocIndex .notesBib records).suffixFor rid = none := rfl

end ChicagoDocIndex

end CampCite.Chicago18
