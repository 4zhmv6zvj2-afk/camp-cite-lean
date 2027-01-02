import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch05_Authors
import CampCite.MLA9.Ch05_Elements
import CampCite.MLA9.Ch05_Sort

namespace CampCite.MLA9

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.Ch05_Authors
open CampCite.MLA9.Ch05_Elements

def isExcludedFromWorksCited (r : MLARecord) : Bool :=
  r.mlaSection.isUnsupported || r.inTextOnly || r.secondaryOnly

def includeInWorksCited (r : MLARecord) : Bool :=
  !isExcludedFromWorksCited r

inductive NameDisambigLevel where
  | surnameOnly
  | initial
  | fullGivenName
  deriving DecidableEq, Repr

/-- Author list for in-text/disambiguation without mapping unused roles over editors. -/
def inTextAuthors (r : MLARecord) : List Contributor :=
  if !r.creators.isEmpty then r.creators
  else if r.mlaSection == .ch05_100_book then r.editors
  else []

def leadStandardPerson? (r : MLARecord) : Option Person :=
  match inTextAuthors r with
  | .person p :: _ =>
    let p' := normalizePersonMLA p
    if p'.isMononym || p'.isStaticOrder || p'.surname.isEmpty then none
    else some p'
  | _ => none

def firstInitialChar? (p : Person) : Option Char :=
  let given := personGivenOrInitials p
  (given.chars.find? isLetterChar).map foldSortChar

def firstInitialDisplay (p : Person) : CleanText :=
  let given := personGivenOrInitials p
  match given.chars.find? isLetterChar with
  | some c =>
    match CleanText.ofChars? [unicodeToUpper c, '.'] with
    | some t => t
    | none => CleanText.empty
  | none => CleanText.empty

def surnameInitKey (p : Person) : List Char × Option Char :=
  (foldSortChars p.surname.chars, firstInitialChar? p)

def fullGivenKey (p : Person) : List Char :=
  foldSortChars (personGivenOrInitials p).chars

def cmpSurnameInit (a b : List Char × Option Char) : Ordering :=
  lexOrd (cmpCharList a.1 b.1) (cmpOptChar a.2 b.2)

def collectDifferingKeys {κ ν : Type} [BEq κ] [BEq ν] : List (κ × ν) → List κ
  | [] | [_] => []
  | (k1, v1) :: (k2, v2) :: rest =>
    let tail := collectDifferingKeys ((k2, v2) :: rest)
    if k1 == k2 && v1 != v2 then k1 :: tail else tail

def collectCollidingValues {κ ν : Type} [BEq κ] [BEq ν] : List (κ × ν) → List ν
  | [] | [_] => []
  | (k1, v1) :: (k2, v2) :: rest =>
    let tail := collectCollidingValues ((k2, v2) :: rest)
    if k1 == k2 && v1 != v2 then v1 :: v2 :: tail else tail

def buildDuplicateIds (records : List MLARecord) : BST (List Char) :=
  let sorted := mergeSort cmpCharList (records.map fun r => r.id.chars)
  bstOfSorted (dedupFirstByKey id (collectAdjacentDups sorted))

def isDupInTree (dupTree : BST (List Char)) (rid : RecordId) : Bool :=
  (bstFind cmpCharList rid.chars dupTree).isSome

def buildRecordMap (dupTree : BST (List Char)) (records : List MLARecord) :
    BST (RecordId × MLARecord) :=
  let pairs := records.filterMap fun r =>
    if isDupInTree dupTree r.id then none else some (r.id, r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

/-- MLA 9th §6.7 level 2: `(foldedSurname, firstInitial)` pairs with 2+ distinct full given names. -/
def buildFullNameKeys (records : List MLARecord) : BST (List Char × Option Char) :=
  let pairs : List ((List Char × Option Char) × List Char) :=
    records.filterMap fun r =>
      if !includeInWorksCited r then none
      else match leadStandardPerson? r with
        | none => none
        | some p =>
          match firstInitialChar? p with
          | none => none
          | some ch => some ((foldSortChars p.surname.chars, some ch), fullGivenKey p)
  let sorted := mergeSort
    (fun a b => lexOrd (cmpSurnameInit a.1 b.1) (cmpCharList a.2 b.2)) pairs
  bstOfSorted (dedupFirstByKey id (collectDifferingKeys sorted))

/-- MLA 9th §6.7 level 1: `foldedSurname` values shared by 2+ distinct authors. -/
def buildInitSurnames (records : List MLARecord) : BST (List Char) :=
  let pairs : List (List Char × List Char) :=
    records.filterMap fun r =>
      if !includeInWorksCited r then none
      else match leadStandardPerson? r with
        | none => none
        | some p => some (foldSortChars p.surname.chars, fullGivenKey p)
  let sorted := mergeSort cmpCharListPair pairs
  bstOfSorted (dedupFirstByKey id (collectDifferingKeys sorted))

def disambigLevelInTrees (fullTree : BST (List Char × Option Char))
    (initTree : BST (List Char)) (p : Person) : NameDisambigLevel :=
  let p' := normalizePersonMLA p
  if (bstFind cmpSurnameInit (surnameInitKey p') fullTree).isSome then
    .fullGivenName
  else if (bstFind cmpCharList (foldSortChars p'.surname.chars) initTree).isSome then
    .initial
  else
    .surnameOnly

def personInTextNameMLA (level : NameDisambigLevel) (p : Person) : CleanText :=
  let p' := normalizePersonMLA p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then personInvertedMLA p'
  else
    match level with
    | .surnameOnly => p'.surname
    | .initial =>
      let initTxt := firstInitialDisplay p'
      if initTxt.isEmpty then p'.surname
      else concatCleanLinear [initTxt, ct " ", p'.surname]
    | .fullGivenName =>
      let given := personGivenOrInitials p'
      if given.isEmpty then p'.surname
      else concatCleanLinear [given, ct " ", p'.surname]

def contributorInTextNameMLA (level : NameDisambigLevel) : Contributor → CleanText
  | .person p => personInTextNameMLA level p
  | .organisation o => (normalizeOrgMLA o).name

def inTextAuthorLabelWith (fullTree : BST (List Char × Option Char))
    (initTree : BST (List Char)) (r : MLARecord) : Option CleanText :=
  let auths := inTextAuthors r
  if auths.isEmpty then
    if r.mlaSection == .ch05_100_social then
      r.handle.bind fun h =>
        let nh := normalizeHandle h
        if nh.isEmpty then none else some nh
    else none
  else
    let leadLevel := match auths with
      | .person p :: _ => disambigLevelInTrees fullTree initTree p
      | _ => .surnameOnly
    match auths with
    | [] => none
    | [a] =>
      let n1 := contributorInTextNameMLA leadLevel a
      if n1.isEmpty then none
      else if r.hasEtAl then some (CleanText.append n1 (ct " et al."))
      else some n1
    | [a, b] =>
      let n1 := contributorInTextNameMLA leadLevel a
      if n1.isEmpty then none
      else if r.hasEtAl then some (CleanText.append n1 (ct " et al."))
      else
        let n2 := contributorInTextNameMLA .surnameOnly b
        if n2.isEmpty then some n1
        else some (concatCleanLinear [n1, ct " and ", n2])
    | a :: _ =>
      let n1 := contributorInTextNameMLA leadLevel a
      if n1.isEmpty then none
      else some (CleanText.append n1 (ct " et al."))

private def isSubtitleSepTok : TitleToken → Bool
  | .punct p => p.chars == [':'] || p.chars == ['?'] || p.chars == ['!'] || p.chars == ['—']
  | _ => false

private def isLeadingArticleTok : TitleToken → Bool
  | .plainWord w =>
    let low := w.chars.map Title.asciiToLower
    low == ['a'] || low == ['a', 'n'] || low == ['t', 'h', 'e']
  | _ => false

private def isMinorPlainTok : TitleToken → Bool
  | .plainWord w => mlaMinorWords.contains (w.chars.map Title.asciiToLower)
  | _ => false

private def stripTrailingMinorToks (revToks : List TitleToken) : List TitleToken :=
  let rec go : List TitleToken → List TitleToken
    | [] => []
    | [single] => [single]
    | tok :: rest =>
      if isMinorPlainTok tok then go rest
      else tok :: rest
  go revToks

private def shortenTitleTokens (toks : List TitleToken) : List TitleToken :=
  let norm := toks.filterMap Title.normalizeToken
  let beforeSub := norm.takeWhile (fun t => !isSubtitleSepTok t)
  let withoutArt :=
    match beforeSub with
    | t :: rest => if isLeadingArticleTok t && Title.hasSubstantiveToken rest then rest else beforeSub
    | [] => []
  let rec takeWords (remWords : Nat) (acc : List TitleToken) : List TitleToken → List TitleToken
    | [] => acc
    | t :: ts =>
      match t with
      | .punct _ =>
        if remWords == 0 then acc
        else takeWords remWords (t :: acc) ts
      | _ =>
        if remWords == 0 then acc
        else takeWords (remWords - 1) (t :: acc) ts
  (stripTrailingMinorToks (takeWords 3 [] withoutArt)).reverse

/-- MLA 9th §6.10 shortened title for §6.8 disambiguation and authorless works. -/
def shortTitleText (r : MLARecord) : CleanText :=
  let explicitOpt := r.shortTitle.bind fun st =>
    if st.isEmpty then none
    else some (stripTrailingDotsAndNoise (renderTitleCaseMLA r.titlePreserveCase st))
  match explicitOpt with
  | some t => t
  | none =>
    if r.title.isEmpty then stripTrailingDotsAndNoise (effectiveTitleText r)
    else
      let shortened := shortenTitleTokens r.title.tokens
      let rendered := stripTrailingDotsAndNoise (renderTitleCaseMLA r.titlePreserveCase { tokens := shortened })
      if !rendered.isEmpty then rendered else stripTrailingDotsAndNoise (effectiveTitleText r)

/-- MLA 9th §6.8: post-§6.7 author labels shared by 2+ distinct Works Cited entries. -/
def buildMultiWorkAuthorKeys (dupTree : BST (List Char))
    (fullTree : BST (List Char × Option Char)) (initTree : BST (List Char))
    (records : List MLARecord) : BST (List Char) :=
  let pairs : List (List Char × List Char) :=
    records.filterMap fun r =>
      if !includeInWorksCited r || isDupInTree dupTree r.id then none
      else (inTextAuthorLabelWith fullTree initTree r).map fun lbl =>
        (foldSortChars lbl.chars, r.id.chars)
  let sorted := mergeSort cmpCharListPair pairs
  bstOfSorted (dedupFirstByKey id (collectDifferingKeys sorted))

/-- Detect records whose (post-§6.7 author label, shortTitle) still collides with another work. -/
def buildCollidingShortTitleIds (dupTree : BST (List Char))
    (fullTree : BST (List Char × Option Char)) (initTree : BST (List Char))
    (multiTree : BST (List Char)) (records : List MLARecord) : List RecordId :=
  let pairs : List ((List Char × List Char) × RecordId) :=
    records.filterMap fun r =>
      if !includeInWorksCited r || isDupInTree dupTree r.id then none
      else
        let stKey := foldTitleSortChars (shortTitleText r).chars
        match inTextAuthorLabelWith fullTree initTree r with
        | some lbl =>
          let lblKey := foldSortChars lbl.chars
          if (bstFind cmpCharList lblKey multiTree).isSome then
            some ((lblKey, stKey), r.id)
          else none
        | none =>
          if stKey.isEmpty then none
          else some (([], stKey), r.id)
  let sorted := mergeSort
    (fun a b => lexOrd (cmpCharListPair a.1 b.1) (cmpCharList a.2.chars b.2.chars)) pairs
  let rawIds := collectCollidingValues sorted
  let sortedIds := mergeSort (fun a b => cmpCharList a.chars b.chars) rawIds
  dedupFirstByKey (fun rid => rid.chars) sortedIds

/-- Precomputed per-record in-text metadata to avoid re-normalizing titles/authors per citation item. -/
structure InTextMeta where
  isUnsupported : Bool
  authorLabel : Option CleanText
  needsTitle : Bool
  shortTitle : CleanText
  isDescription : Bool
  isStandalone : Bool
  fallbackLoc : Option CleanText

def buildInTextMeta (fullTree : BST (List Char × Option Char))
    (initTree : BST (List Char)) (multiTree : BST (List Char))
    (r : MLARecord) : InTextMeta :=
  let authLbl := inTextAuthorLabelWith fullTree initTree r
  let needsT := match authLbl with
    | some lbl => (bstFind cmpCharList (foldSortChars lbl.chars) multiTree).isSome
    | none => false
  let st := if needsT || authLbl.isNone then shortTitleText r else CleanText.empty
  let fb := if authLbl.isNone && st.isEmpty then
      match r.url with
      | some u => some (formatUrlMLA u)
      | none => r.doi.map formatDoiMLA
    else none
  { isUnsupported := r.mlaSection.isUnsupported
    authorLabel := authLbl
    needsTitle := needsT
    shortTitle := st
    isDescription := isEffectiveDescription r
    isStandalone := isStandaloneWork r
    fallbackLoc := fb }

def buildInTextMetaMap (dupTree : BST (List Char))
    (fullTree : BST (List Char × Option Char)) (initTree : BST (List Char))
    (multiTree : BST (List Char)) (records : List MLARecord) : BST (RecordId × InTextMeta) :=
  let pairs := records.filterMap fun r =>
    if isDupInTree dupTree r.id then none
    else some (r.id, buildInTextMeta fullTree initTree multiTree r)
  let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) pairs
  bstOfSorted (dedupFirstByKey (fun p => p.1.chars) sorted)

structure MLADocIndex where
  recordMap : BST (RecordId × MLARecord)
  inTextMetaMap : BST (RecordId × InTextMeta)
  duplicateIds : BST (List Char)
  fullNameKeys : BST (List Char × Option Char)
  initSurnames : BST (List Char)
  multiWorkAuthorKeys : BST (List Char)
  collidingShortTitleIds : List RecordId

def buildMLADocIndex (records : List MLARecord) : MLADocIndex :=
  let dupTree := buildDuplicateIds records
  let recMap := buildRecordMap dupTree records
  let fullTree := buildFullNameKeys records
  let initTree := buildInitSurnames records
  let multiTree := buildMultiWorkAuthorKeys dupTree fullTree initTree records
  let collIds := buildCollidingShortTitleIds dupTree fullTree initTree multiTree records
  let metaMap := buildInTextMetaMap dupTree fullTree initTree multiTree records
  { recordMap := recMap
    inTextMetaMap := metaMap
    duplicateIds := dupTree
    fullNameKeys := fullTree
    initSurnames := initTree
    multiWorkAuthorKeys := multiTree
    collidingShortTitleIds := collIds }

namespace MLADocIndex

def lookupRecord (idx : MLADocIndex) (rid : RecordId) : Option MLARecord :=
  (bstFind (fun k (e : RecordId × MLARecord) => cmpCharList k e.1.chars) rid.chars idx.recordMap).map Prod.snd

def lookupInTextMeta (idx : MLADocIndex) (rid : RecordId) : Option InTextMeta :=
  (bstFind (fun k (e : RecordId × InTextMeta) => cmpCharList k e.1.chars) rid.chars idx.inTextMetaMap).map Prod.snd

def isDuplicateId (idx : MLADocIndex) (rid : RecordId) : Bool :=
  isDupInTree idx.duplicateIds rid

def disambigLevel (idx : MLADocIndex) (p : Person) : NameDisambigLevel :=
  disambigLevelInTrees idx.fullNameKeys idx.initSurnames p

def inTextAuthorLabel (idx : MLADocIndex) (r : MLARecord) : Option CleanText :=
  inTextAuthorLabelWith idx.fullNameKeys idx.initSurnames r

def needsTitleDisambig (idx : MLADocIndex) (r : MLARecord) : Bool :=
  match idx.inTextAuthorLabel r with
  | some lbl => (bstFind cmpCharList (foldSortChars lbl.chars) idx.multiWorkAuthorKeys).isSome
  | none => false

end MLADocIndex

end CampCite.MLA9
