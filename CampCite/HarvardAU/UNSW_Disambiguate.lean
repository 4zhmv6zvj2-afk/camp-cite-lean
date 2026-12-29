import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_Jurisdiction
import CampCite.HarvardAU.UNSW_Sort

namespace CampCite.HarvardAU

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

def isExcludedFromIndex (r : HarvardAURecord) : Bool :=
  r.harvardSection.isRefused || r.inTextOnly || r.secondaryOnly

def includeInBibliography (r : HarvardAURecord) : Bool :=
  !isExcludedFromIndex r

def normalizedCreators (r : HarvardAURecord) : List Contributor :=
  (primaryCreators r).1

def leadPerson? (r : HarvardAURecord) : Option Person :=
  match normalizedCreators r with
  | .person p :: _ =>
    let p' := normalizePersonUNSW p
    if p'.isMononym || p'.isStaticOrder || p'.surname.isEmpty then none else some p'
  | _ => none

/-- UNSW in-text personal name: parenthetical inverted (`Smith, A K`), narrative leading (`A K Smith`). -/
def personInTextNameUNSW (withInit parenthetical : Bool) (p : Person) : CleanText :=
  let p' := normalizePersonUNSW p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    if p'.initials.isEmpty then p'.surname
    else if p'.surname.isEmpty then p'.initials
    else CleanText.concat [p'.surname, ct " ", p'.initials]
  else if p'.surname.isEmpty then CleanText.empty
  else if withInit then
    let inits := formatInitialsSpaced p'.initials
    if inits.isEmpty then p'.surname
    else if parenthetical then
      CleanText.concat [p'.surname, ct ", ", inits]
    else
      match p'.particle with
      | some part => CleanText.concat [inits, ct " ", part, ct " ", p'.surname]
      | none => CleanText.concat [inits, ct " ", p'.surname]
  else p'.surname

def contributorInTextNameUNSW (withInit parenthetical : Bool) : Contributor → CleanText
  | .person p => personInTextNameUNSW withInit parenthetical p
  | .organisation o => (normalizeOrgUNSW o).name

def suffixChar (idx : Nat) : Char :=
  match idx with
  | 0 => 'a' | 1 => 'b' | 2 => 'c' | 3 => 'd' | 4 => 'e' | 5 => 'f'
  | 6 => 'g' | 7 => 'h' | 8 => 'i' | 9 => 'j' | 10 => 'k' | 11 => 'l'
  | 12 => 'm' | 13 => 'n' | 14 => 'o' | 15 => 'p' | 16 => 'q' | 17 => 'r'
  | 18 => 's' | 19 => 't' | 20 => 'u' | 21 => 'v' | 22 => 'w' | 23 => 'x'
  | 24 => 'y' | _ => 'z'

def suffixChar? (idx : Nat) : Option Char :=
  if idx < 26 then some (suffixChar idx) else none

def normalizeOrgKey (t : CleanText) : List Char :=
  foldSortChars (stripTrailingCommasAndDotsClean t).chars

def sameContributorIdentity : Contributor → Contributor → Bool
  | .person a, .person b =>
    let pa := normalizePersonUNSW a
    let pb := normalizePersonUNSW b
    foldSortChars pa.surname.chars == foldSortChars pb.surname.chars &&
    foldSortChars (formatInitialsStacked pa.initials).chars ==
      foldSortChars (formatInitialsStacked pb.initials).chars &&
    pa.isStaticOrder == pb.isStaticOrder && pa.isMononym == pb.isMononym
  | .organisation a, .organisation b =>
    normalizeOrgKey (normalizeOrgUNSW a).name == normalizeOrgKey (normalizeOrgUNSW b).name
  | _, _ => false

def sameContributorList (ca cb : List Contributor) : Bool :=
  ca.length == cb.length && (ca.zip cb).all (fun p => sameContributorIdentity p.1 p.2)

def renderNoAuthorTitleText (r : HarvardAURecord) : CleanText :=
  let wt := match r.shortTitle with
    | some st => if st.isEmpty then r.title else st
    | none => r.title
  stripStrayTrailingPeriod (renderTitleMinimal true wt)

structure HarvardAUDocIndex where
  recordMap : BST (RecordId × HarvardAURecord)
  duplicateIds : BST (List Char)
  collidingOrgShortNames : BST (List Char)
  leadInitSurnames : BST (List Char)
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
        if ky == prev then go prev ys else y :: go ky ys
    x :: go (keyOf x) xs

private def buildDuplicateIds (records : List HarvardAURecord) : BST (List Char) :=
  let sorted := mergeSort cmpCharList (records.map (fun r => r.id.chars))
  let rec collect : List (List Char) → List (List Char)
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then a :: collect (b :: rest) else collect (b :: rest)
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def isDupInTree (dupTree : BST (List Char)) (rid : RecordId) : Bool :=
  (bstFind cmpCharList rid.chars dupTree).isSome

private def buildRecordMap (dupTree : BST (List Char)) (records : List HarvardAURecord) :
    BST (RecordId × HarvardAURecord) :=
  let pairs := records.filterMap fun r =>
    if isDupInTree dupTree r.id then none else some (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def buildCollidingOrgShortNames (records : List HarvardAURecord) : BST (List Char) :=
  let pairs := records.flatMap fun r =>
    if r.harvardSection.isRefused || r.inTextOnly then []
    else
      (normalizedCreators r).filterMap fun c =>
        match c with
        | .organisation o =>
          let o' := normalizeOrgUNSW o
          let nameKey := normalizeOrgKey o'.name
          if nameKey.isEmpty then none
          else match o'.shortName with
            | some sn =>
              let snKey := normalizeOrgKey sn
              if snKey.isEmpty then some (nameKey, nameKey) else some (snKey, nameKey)
            | none => some (nameKey, nameKey)
        | .person _ => none
  let sorted := mergeSort cmpCharListPair pairs
  let rec collect : List (List Char × List Char) → List (List Char)
    | [] | [_] => []
    | (s1, n1) :: (s2, n2) :: rest =>
      let tail := collect ((s2, n2) :: rest)
      if s1 == s2 && n1 != n2 then s1 :: tail else tail
  bstOfSorted (dedupFirstByKey id (collect sorted))

/-- UNSW same-surname different-author disambiguation across all bibliography works. -/
private def buildLeadInitSurnames (records : List HarvardAURecord) : BST (List Char) :=
  let pairs := records.filterMap fun r =>
    if isExcludedFromIndex r then none
    else match leadPerson? r with
      | none => none
      | some p =>
        let inits := foldSortChars (formatInitialsSpaced p.initials).chars
        if inits.isEmpty then none else some (foldSortChars p.surname.chars, inits)
  let sorted := mergeSort cmpCharListPair pairs
  let rec collect : List (List Char × List Char) → List (List Char)
    | [] | [_] => []
    | (s1, i1) :: (s2, i2) :: rest =>
      let tail := collect ((s2, i2) :: rest)
      if s1 == s2 && i1 != i2 then s1 :: tail else tail
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def needsLeadInitInTree (tree : BST (List Char)) (r : HarvardAURecord) : Bool :=
  match leadPerson? r with
  | none => false
  | some p => (bstFind cmpCharList (foldSortChars p.surname.chars) tree).isSome

private inductive CreatorCollKey where
  | soleOrg (key : List Char)
  | title (isItalic : Bool) (text : List Char)
  | authors (keys : List (List Char)) (hasEtAl : Bool)
  | empty (id : List Char)
  deriving DecidableEq

private def cmpBool (a b : Bool) : Ordering :=
  match a, b with
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

private def cmpCreatorCollKey (a b : CreatorCollKey) : Ordering :=
  match a, b with
  | .soleOrg x, .soleOrg y => cmpCharList x y
  | .title ix tx, .title iy ty => lexOrd (cmpBool ix iy) (cmpCharList tx ty)
  | .authors kx ex, .authors ky ey => lexOrd (cmpCharListList kx ky) (cmpBool ex ey)
  | .empty x, .empty y => cmpCharList x y
  | x, y =>
    let tag : CreatorCollKey → Nat
      | .soleOrg _ => 0 | .title _ _ => 1 | .authors _ _ => 2 | .empty _ => 3
    cmpNat (tag x) (tag y)

/-- UNSW Harvard uses `et al.` from 4+ authors, so 2-3 authors distinguish by full surname list; 4+ collide on lead author. -/
private def inTextCreatorCollisionKey (leadTree : BST (List Char)) (r : HarvardAURecord) :
    CreatorCollKey :=
  if r.harvardSection.isLegal then
    let segTxt := concatCleanLinear (legalInTextRuns r |>.map fun s => match s with
      | .plain t | .italic t => t)
    .title true (foldSortChars segTxt.chars)
  else
    let cs := normalizedCreators r
    match cs with
    | [] =>
      let t := renderNoAuthorTitleText r
      if !t.isEmpty then .title (isRecordItalicTitleInText r) (foldSortChars t.chars)
      else .empty r.id.chars
    | [.organisation o] =>
      if r.hasEtAl then
        .authors [normalizeOrgKey (normalizeOrgUNSW o).name] true
      else
        .soleOrg (normalizeOrgKey (normalizeOrgUNSW o).name)
    | [.person p] =>
      let p' := normalizePersonUNSW p
      if p'.isMononym && !r.hasEtAl then
        .soleOrg (normalizeOrgKey p'.surname)
      else
        let withInit := needsLeadInitInTree leadTree r
        let leadKey := foldSortChars (personInTextNameUNSW withInit true p).chars
        .authors [leadKey] r.hasEtAl
    | c1 :: rest =>
      let withInit := needsLeadInitInTree leadTree r
      let leadKey := foldSortChars (contributorInTextNameUNSW withInit true c1).chars
      if cs.length >= 4 || r.hasEtAl then
        .authors [leadKey] true
      else
        let restKeys := rest.map (fun c => foldSortChars (contributorInTextNameUNSW false true c).chars)
        .authors (leadKey :: restKeys) false

private structure SuffixWorkItem where
  collKey : CreatorCollKey × List Char
  sortKey : UNSWSortKey
  recordId : RecordId

private def cmpSuffixWorkItem (a b : SuffixWorkItem) : Ordering :=
  lexOrd (lexOrd (cmpCreatorCollKey a.collKey.1 b.collKey.1) (cmpCharList a.collKey.2 b.collKey.2))
    (lexOrd (unswCompareKey a.sortKey b.sortKey) (cmpCharList a.recordId.chars b.recordId.chars))

private def assignGroupSuffixes (grp : List SuffixWorkItem) :
    List (RecordId × Option Char) × List RecordId :=
  if grp.length <= 1 then
    (grp.map fun it => (it.recordId, none), [])
  else
    let rec go (i : Nat) : List SuffixWorkItem → List (RecordId × Option Char)
      | [] => []
      | it :: rest => (it.recordId, suffixChar? i) :: go (i + 1) rest
    let overflow := if grp.length > 26 then grp.take 1 |>.map SuffixWorkItem.recordId else []
    (go 0 grp, overflow)

private def splitAndAssignGroups : List SuffixWorkItem →
    List (RecordId × Option Char) × List RecordId
  | [] => ([], [])
  | x :: xs =>
    let rec collectRun (k : CreatorCollKey × List Char) (acc : List SuffixWorkItem) :
        List SuffixWorkItem → List (RecordId × Option Char) × List RecordId
      | [] => assignGroupSuffixes acc.reverse
      | y :: ys =>
        if y.collKey == k then collectRun k (y :: acc) ys
        else
          let (s1, o1) := assignGroupSuffixes acc.reverse
          let (s2, o2) := collectRun y.collKey [y] ys
          (s1 ++ s2, o1 ++ o2)
    collectRun x.collKey [x] xs

private def zipWithRank (n : Nat) : List (UNSWSortKey × HarvardAURecord) → List (RecordId × Nat)
  | [] => []
  | (_, r) :: rest => (r.id, n) :: zipWithRank (n + 1) rest

private def buildSortRankMap (dupTree : BST (List Char))
    (keyed : List (UNSWSortKey × HarvardAURecord)) : BST (RecordId × Nat) :=
  let uniqueKeyed := keyed.filter (fun p => !isDupInTree dupTree p.2.id)
  let ordered := mergeSort
    (fun a b => lexOrd (unswCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)) uniqueKeyed
  let ranked := zipWithRank 0 ordered
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) ranked
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

def buildHarvardAUDocIndex (records : List HarvardAURecord) : HarvardAUDocIndex :=
  let dupTree := buildDuplicateIds records
  let recMap := buildRecordMap dupTree records
  let collidingOrgs := buildCollidingOrgShortNames records
  let leadTree := buildLeadInitSurnames records
  let keyedAll := records.map fun r => (makeUNSWSortKey r, r)
  let rankTree := buildSortRankMap dupTree keyedAll
  let items : List SuffixWorkItem := keyedAll.filterMap fun (sk, r) =>
    if !includeInBibliography r || isDupInTree dupTree r.id then none
    else
      let dateChars :=
        if r.harvardSection.isLegal then (legalInTextDate r none).chars
        else (dateBaseText (effectiveBibDate r)).chars
      some
        { collKey := (inTextCreatorCollisionKey leadTree r, dateChars)
          sortKey := sk
          recordId := r.id }
  let sortedItems := mergeSort cmpSuffixWorkItem items
  let (suffixPairs, overflowIds) := splitAndAssignGroups sortedItems
  let sortedSuffixes := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) suffixPairs
  { recordMap := recMap
    duplicateIds := dupTree
    collidingOrgShortNames := collidingOrgs
    leadInitSurnames := leadTree
    suffixMap := bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sortedSuffixes)
    sortRankMap := rankTree
    overflowGroupIds := overflowIds }

namespace HarvardAUDocIndex

def lookupRecord (idx : HarvardAUDocIndex) (rid : RecordId) : Option HarvardAURecord :=
  (bstFind (fun k (e : RecordId × HarvardAURecord) => cmpCharList k e.1.chars)
    rid.chars idx.recordMap).map Prod.snd

def isDuplicateId (idx : HarvardAUDocIndex) (rid : RecordId) : Bool :=
  isDupInTree idx.duplicateIds rid

def isCollidingOrgShortName (idx : HarvardAUDocIndex) (sn : CleanText) : Bool :=
  (bstFind cmpCharList (normalizeOrgKey sn) idx.collidingOrgShortNames).isSome

def needsLeadInitial (idx : HarvardAUDocIndex) (r : HarvardAURecord) : Bool :=
  needsLeadInitInTree idx.leadInitSurnames r

def suffixFor (idx : HarvardAUDocIndex) (rid : RecordId) : Option Char :=
  match bstFind (fun k (e : RecordId × Option Char) => cmpCharList k e.1.chars)
      rid.chars idx.suffixMap with
  | some (_, suf) => suf
  | none => none

def sortRankFor (idx : HarvardAUDocIndex) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars)
    rid.chars idx.sortRankMap).map Prod.snd

end HarvardAUDocIndex

private def cmpOptCharListAU : Option (List Char) → Option (List Char) → Ordering
  | none, none => .eq | none, some _ => .lt | some _, none => .gt
  | some a, some b => cmpCharList a b

private def locatorTagAU : Locator → Nat
  | .single _ => 0 | .numericRange _ _ => 1 | .alphaRange _ _ => 2
  | .roman _ => 3 | .list _ => 4 | .articleNumber _ => 5
  | .para _ _ => 6 | .statute _ => 7 | .timestamp _ => 8
  | .actSceneLine _ _ _ => 9 | .custom _ => 10

private def cmpLocatorAU (a b : Locator) : Ordering :=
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
  | x, y => cmpNat (locatorTagAU x) (locatorTagAU y)

private def cmpOptLocatorAU : Option Locator → Option Locator → Ordering
  | none, none => .eq | none, some _ => .lt | some _, none => .gt
  | some a, some b => cmpLocatorAU a b

private structure NormItemKeyAU where
  recordId : List Char
  secondaryOf : Option (List Char)
  suppressAuthor : Bool
  locator : Option Locator
  primaryLocator : Option Locator
  prefixNorm : Option (List Char)
  suffixNorm : Option (List Char)

private def makeNormItemKeyAU (it : CitationItem) : NormItemKeyAU :=
  { recordId := it.recordId.chars
    secondaryOf := it.secondaryOf.map CleanText.chars
    suppressAuthor := it.suppressAuthor
    locator := it.locator
    primaryLocator := it.primaryLocator
    prefixNorm := (Core.FormatNormalize.optTrimNonBlank it.prefixText).map CleanText.chars
    suffixNorm := (Core.FormatNormalize.optTrimNonBlank it.suffixText).map CleanText.chars }

private def cmpNormItemKeyAU (a b : NormItemKeyAU) : Ordering :=
  lexOrd (cmpCharList a.recordId b.recordId)
    (lexOrd (cmpOptCharListAU a.secondaryOf b.secondaryOf)
      (lexOrd (cmpBool a.suppressAuthor b.suppressAuthor)
        (lexOrd (cmpOptLocatorAU a.locator b.locator)
          (lexOrd (cmpOptLocatorAU a.primaryLocator b.primaryLocator)
            (lexOrd (cmpOptCharListAU a.prefixNorm b.prefixNorm)
              (cmpOptCharListAU a.suffixNorm b.suffixNorm))))))

def dedupSortedClusterItemsAU (items : List CitationItem) : List CitationItem :=
  let rec go (seen : KeySet NormItemKeyAU) : List CitationItem → List CitationItem
    | [] => []
    | it :: rest =>
      let k := makeNormItemKeyAU it
      if seen.contains cmpNormItemKeyAU k then go seen rest
      else it :: go (seen.insert cmpNormItemKeyAU k) rest
  go .empty items

end CampCite.HarvardAU
