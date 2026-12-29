import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch11_Legal
import CampCite.APA7.Ch09_Sort

namespace CampCite.APA7

open CampCite.Core

def isPersonalComm (r : APARecord) : Bool :=
  r.inTextOnly && !r.secondaryOnly

def isExcludedFromIndex (r : APARecord) : Bool :=
  r.apaSection.isUnsupported || r.inTextOnly || r.secondaryOnly

def includeInBibliography (r : APARecord) : Bool :=
  !isExcludedFromIndex r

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
  else if withInit && !CleanText.isBlank p'.initials && !CleanText.isBlank p'.surname then
    match p'.particle with
    | some part => CleanText.concat [p'.initials, ct " ", part, ct " ", p'.surname]
    | none => personInTextName true p'
  else personInTextName false p'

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

def normalizeOrgKey (t : CleanText) : List Char :=
  let trimmed := (t.chars.reverse.dropWhile (fun c => c == '.' || isUnicodeWhitespace c)).reverse
  foldSortChars trimmed

def normalizeInitialsKey (cs : List Char) : List Char :=
  (cs.map foldSortChar).filter (fun c => c != '.' && !isUnicodeWhitespace c)

def sameContributorIdentity : Contributor → Contributor → Bool
  | .person a, .person b =>
    let pa := Core.FormatNormalize.normalizePerson a
    let pb := Core.FormatNormalize.normalizePerson b
    pa.surname == pb.surname && pa.initials == pb.initials &&
    pa.particle == pb.particle && pa.suffix == pb.suffix &&
    pa.isStaticOrder == pb.isStaticOrder && pa.isMononym == pb.isMononym
  | .organisation a, .organisation b =>
    normalizeOrgKey (Core.FormatNormalize.normalizeOrg a).name ==
    normalizeOrgKey (Core.FormatNormalize.normalizeOrg b).name
  | _, _ => false

def sameContributorList (ca cb : List Contributor) : Bool :=
  ca.length == cb.length && (ca.zip cb).all (fun p => sameContributorIdentity p.1 p.2)

private def preserveMixedWord : TitleToken → TitleToken
  | .plainWord w => if FormatCommon.hasUpperAscii w.chars then .properNoun w else .plainWord w
  | tok => tok

def renderNoAuthorTitleText (r : APARecord) : CleanText :=
  let wt := match r.shortTitle with
    | some st => if st.isEmpty then FormatMeta.shortenNoAuthorTitle r.title else st
    | none => FormatMeta.shortenNoAuthorTitle r.title
  let wt' := if r.titlePreserveCase then { tokens := wt.tokens.map preserveMixedWord } else wt
  FormatCommon.stripTrailingDotClean
    (FormatCommon.collapseTerminalPunctClean (FormatCommon.renderTitleCase wt'))

def reviewGenreBracket? (r : APARecord) : Option CleanText :=
  if r.apaSection != .ch10_7_review then none
  else
    match Core.FormatNormalize.optTrimNonBlank r.genre with
    | none => none
    | some g =>
      let b := FormatMeta.stackedBracketsText [] (some g)
      if b.isEmpty then none
      else some <| match h : b.chars with
        | ' ' :: rest =>
          ⟨rest, by
            have hc := b.clean; rw [h] at hc
            simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc; exact hc.2⟩
        | _ => b

structure APADocIndex where
  recordMap : BST (RecordId × APARecord)
  duplicateIds : BST (List Char)
  collidingOrgShortNames : BST (List Char)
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

private def buildDuplicateIds (records : List APARecord) : BST (List Char) :=
  let sorted := mergeSort cmpCharList (records.map (fun r => r.id.chars))
  let rec collect : List (List Char) → List (List Char)
    | [] | [_] => []
    | a :: b :: rest =>
      if a == b then a :: collect (b :: rest)
      else collect (b :: rest)
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def isDupInTree (dupTree : BST (List Char)) (rid : RecordId) : Bool :=
  (bstFind cmpCharList rid.chars dupTree).isSome

private def buildCollidingOrgShortNames (records : List APARecord) : BST (List Char) :=
  let pairs := records.flatMap fun r =>
    if isExcludedFromIndex r then []
    else
      (normalizedCreators r).filterMap fun c =>
        match c with
        | .organisation o =>
          let o' := Core.FormatNormalize.normalizeOrg o
          if o'.name.isEmpty then none
          else o'.shortName.bind fun sn =>
            let snKey := normalizeOrgKey sn
            if snKey.isEmpty then none else some (snKey, normalizeOrgKey o'.name)
        | .person _ => none
  let sorted := mergeSort cmpCharListPair pairs
  let rec collect : List (List Char × List Char) → List (List Char)
    | [] | [_] => []
    | (s1, n1) :: (s2, n2) :: rest =>
      let tail := collect ((s2, n2) :: rest)
      if s1 == s2 && n1 != n2 then s1 :: tail else tail
  bstOfSorted (dedupFirstByKey id (collect sorted))

private def buildRecordMap (dupTree : BST (List Char)) (records : List APARecord) :
    BST (RecordId × APARecord) :=
  let pairs := records.filterMap fun r =>
    if isDupInTree dupTree r.id then none else some (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

private def lookupInRecordMap (tree : BST (RecordId × APARecord)) (rid : RecordId) :
    Option APARecord :=
  (bstFind (fun k (e : RecordId × APARecord) => cmpCharList k e.1.chars) rid.chars tree).map Prod.snd

/-- APA 7th §8.20: lead-author initials disambiguate different first authors sharing a surname across ALL years. -/
private def buildLeadInitSurnames (records : List APARecord) : BST (List Char) :=
  let pairs := records.filterMap fun r =>
    if isExcludedFromIndex r then none
    else match leadPerson? r with
      | none => none
      | some p => some (foldSortChars p.surname.chars, normalizeInitialsKey p.initials.chars)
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

private def recordDateCollisionKey (r : APARecord) : List Char :=
  if r.apaSection.isLegal then
    match Ch11_Legal.legalInTextDate r none with
    | some d => d.chars
    | none => []
  else (FormatDates.inTextDate r.date r.originalDate none).chars

private def buildEtAlCountMap (dupTree : BST (List Char)) (leadTree : BST (List Char))
    (records : List APARecord) : BST (RecordId × Nat) :=
  let items : List EtAlItem := records.filterMap fun r =>
    if isExcludedFromIndex r || isDupInTree dupTree r.id then none
    else
      let cs := normalizedCreators r
      if cs.length < 3 && !(r.hasEtAl && !cs.isEmpty) then none
      else
        let withInit := needsLeadInitInTree leadTree r
        let keys := authorInTextKeys withInit cs
        match keys with
        | leadKey :: _ =>
          some { bucketKey := (leadKey, recordDateCollisionKey r)
                 authorKeys := keys
                 recordId := r.id }
        | [] => none
  let sorted := mergeSort (fun a b => cmpCharListPair a.bucketKey b.bucketKey) items
  let resolved := splitAndResolveEtAl sorted
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) resolved
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

private def etAlCountInTree (tree : BST (RecordId × Nat)) (r : APARecord) : Nat :=
  let n := (normalizedCreators r).length
  if n < 3 && !r.hasEtAl then n
  else
    match bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) r.id.chars tree with
    | some (_, k) => k
    | none => 1

private inductive CreatorCollKey where
  | legal (label : List Char)
  | title (text : List Char)
  | reviewGenre (text : List Char)
  | url (text : List Char)
  | doi (text : List Char)
  | empty (id : List Char)
  | authors (keys : List (List Char)) (hasEtAl : Bool)
  deriving DecidableEq

private def cmpBool (a b : Bool) : Ordering :=
  match a, b with
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

private def cmpCreatorCollKey (a b : CreatorCollKey) : Ordering :=
  match a, b with
  | .legal x, .legal y => cmpCharList x y
  | .title x, .title y => cmpCharList x y
  | .reviewGenre x, .reviewGenre y => cmpCharList x y
  | .url x, .url y => cmpCharList x y
  | .doi x, .doi y => cmpCharList x y
  | .empty x, .empty y => cmpCharList x y
  | .authors kx ex, .authors ky ey => lexOrd (cmpCharListList kx ky) (cmpBool ex ey)
  | x, y =>
    let tag : CreatorCollKey → Nat
      | .legal _ => 0 | .title _ => 1 | .reviewGenre _ => 2
      | .url _ => 3 | .doi _ => 4 | .empty _ => 5 | .authors _ _ => 6
    cmpNat (tag x) (tag y)

private def inTextCreatorCollisionKey (leadTree : BST (List Char))
    (etAlTree : BST (RecordId × Nat)) (r : APARecord) : CreatorCollKey :=
  if r.apaSection.isLegal then
    .legal (foldSortChars (Ch11_Legal.legalInTextLabel r).chars)
  else
    let cs := normalizedCreators r
    if cs.isEmpty then
      let t := renderNoAuthorTitleText r
      if !t.isEmpty then .title (foldSortChars t.chars)
      else match reviewGenreBracket? r with
        | some g => .reviewGenre (foldSortChars g.chars)
        | none => match r.url with
          | some u => .url (foldSortChars u.raw.chars)
          | none => match r.doi with
            | some d => .doi (foldSortChars d.raw.chars)
            | none => .empty r.id.chars
    else
      let withInit := needsLeadInitInTree leadTree r
      let keys := authorInTextKeys withInit cs
      if cs.length < 3 && !r.hasEtAl then
        .authors keys false
      else
        let k := etAlCountInTree etAlTree r
        if k >= cs.length then .authors keys r.hasEtAl
        else .authors (keys.take k) true

private structure SuffixWorkItem where
  collKey : CreatorCollKey × List Char
  sortKey : APASortKey
  recordId : RecordId

/-- APA 7th §8.19 / §9.47: assign `a`/`b`/`c` suffixes strictly in alphabetical reference-list order. -/
private def cmpSuffixWorkItem (a b : SuffixWorkItem) : Ordering :=
  lexOrd (lexOrd (cmpCreatorCollKey a.collKey.1 b.collKey.1) (cmpCharList a.collKey.2 b.collKey.2))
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
    let rec collectRun (k : CreatorCollKey × List Char) (acc : List SuffixWorkItem) :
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

private def buildSortRankMap (dupTree : BST (List Char))
    (keyed : List (APASortKey × APARecord)) : BST (RecordId × Nat) :=
  let uniqueKeyed := keyed.filter (fun p => !isDupInTree dupTree p.2.id)
  let ordered := mergeSort
    (fun a b => lexOrd (apaCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)) uniqueKeyed
  let ranked := zipWithRank 0 ordered
  let byId := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) ranked
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) byId)

def buildAPADocIndex (records : List APARecord) : APADocIndex :=
  let dupTree := buildDuplicateIds records
  let recMap := buildRecordMap dupTree records
  let collidingOrgs := buildCollidingOrgShortNames records
  let leadTree := buildLeadInitSurnames records
  let etAlTree := buildEtAlCountMap dupTree leadTree records
  let keyedAll := records.map fun r => (makeAPASortKey r, r)
  let rankTree := buildSortRankMap dupTree keyedAll
  let items : List SuffixWorkItem := keyedAll.filterMap fun (sk, r) =>
    if !includeInBibliography r || isDupInTree dupTree r.id then none
    else some
      { collKey := (inTextCreatorCollisionKey leadTree etAlTree r, recordDateCollisionKey r)
        sortKey := sk
        recordId := r.id }
  let sortedItems := mergeSort cmpSuffixWorkItem items
  let (suffixPairs, overflowIds) := splitAndAssignGroups sortedItems
  let sortedSuffixes := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) suffixPairs
  { recordMap := recMap
    duplicateIds := dupTree
    collidingOrgShortNames := collidingOrgs
    leadInitSurnames := leadTree
    etAlCountMap := etAlTree
    suffixMap := bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sortedSuffixes)
    sortRankMap := rankTree
    overflowGroupIds := overflowIds }

namespace APADocIndex

def lookupRecord (idx : APADocIndex) (rid : RecordId) : Option APARecord :=
  lookupInRecordMap idx.recordMap rid

def isDuplicateId (idx : APADocIndex) (rid : RecordId) : Bool :=
  isDupInTree idx.duplicateIds rid

def isCollidingOrgShortName (idx : APADocIndex) (sn : CleanText) : Bool :=
  (bstFind cmpCharList (normalizeOrgKey sn) idx.collidingOrgShortNames).isSome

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
