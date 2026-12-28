import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.MergeSort

namespace CampCite.CTR13

open CampCite.Core

inductive CreatorlessHeading where
  | container (text : CleanText)
  | title (text : CleanText) (isPartWork : Bool) (isNonItalic : Bool)
  | url (text : CleanText)
  | none
  deriving DecidableEq, Repr

def hasNonBlankContainer (r : CTRRecord) : Bool :=
  match r.containerTitle with
  | some c => !CleanText.isBlank c.render
  | none => false

def isPartWorkRecord (r : CTRRecord) : Bool :=
  r.ctrSection.isPartWorkWithContainer (hasNonBlankContainer r)

/-- Unified creatorless fallback heading shared across InText, Disambiguate, and Sort. -/
def effectiveCreatorlessHeading (r : CTRRecord) : CreatorlessHeading :=
  let containerOpt : Option CleanText :=
    if r.ctrSection.isContainerLedWhenCreatorless then
      match r.containerTitle with
      | some c => if CleanText.isBlank c.render then none else some c.render
      | none => none
    else none
  match containerOpt with
  | some c => .container c
  | none =>
    let titleTxt := r.title.renderSentenceCase
    if !r.title.isEmpty && !CleanText.isBlank titleTxt then
      .title titleTxt (isPartWorkRecord r) r.ctrSection.isNonItalicWork
    else
      match r.url with
      | some u => .url u.raw
      | none =>
        match r.doi with
        | some d => .url d.raw
        | none => .none

def creatorlessSortKey (r : CTRRecord) : ContributorSortKey :=
  match effectiveCreatorlessHeading r with
  | .container c => { primary := foldTitleSortChars c.chars, secondary := [], tertiary := [] }
  | .title t _ _ => { primary := foldTitleSortChars t.chars, secondary := [], tertiary := [] }
  | .url u => { primary := foldSortChars u.chars, secondary := [], tertiary := [] }
  | .none => { primary := [], secondary := [], tertiary := [] }

structure SortKey where
  creatorKeys : List ContributorSortKey
  dateRank : Nat × Nat × Nat
  titleKey : List Char
  deriving DecidableEq, Repr

def lexOrd (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | o => o

def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

def cmpChar (a b : Char) : Ordering :=
  cmpNat a.toNat b.toNat

def cmpCharList : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c1 :: cs1, c2 :: cs2 => lexOrd (cmpChar c1 c2) (cmpCharList cs1 cs2)

def cmpCharListList : List (List Char) → List (List Char) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s1 :: ss1, s2 :: ss2 => lexOrd (cmpCharList s1 s2) (cmpCharListList ss1 ss2)

def cmpContributorSortKey (a b : ContributorSortKey) : Ordering :=
  lexOrd (cmpCharList a.primary b.primary)
    (lexOrd (cmpCharList a.secondary b.secondary) (cmpCharList a.tertiary b.tertiary))

def cmpContributorSortKeyList : List ContributorSortKey → List ContributorSortKey → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | k1 :: ks1, k2 :: ks2 =>
    lexOrd (cmpContributorSortKey k1 k2) (cmpContributorSortKeyList ks1 ks2)

def cmpNatPair (a b : Nat × Nat) : Ordering :=
  lexOrd (cmpNat a.1 b.1) (cmpNat a.2 b.2)

def cmpNatTriple (a b : Nat × Nat × Nat) : Ordering :=
  lexOrd (cmpNat a.1 b.1) (lexOrd (cmpNat a.2.1 b.2.1) (cmpNat a.2.2 b.2.2))

def cmpCharListPair (a b : List Char × List Char) : Ordering :=
  lexOrd (cmpCharList a.1 b.1) (cmpCharList a.2 b.2)

def etAlSortMarker : ContributorSortKey :=
  { primary := ['e', 't', ' ', 'a', 'l', '.'], secondary := [], tertiary := [] }

/-- In-text creator sort key: surname-first, article-stripped, omitting hidden co-author initials/names. -/
def inTextCreatorSortKey (withLeadInit : Bool) (r : CTRRecord) : List ContributorSortKey :=
  match r.creators with
  | [] => [creatorlessSortKey r]
  | [c1] => [contributorInTextSortKey withLeadInit c1]
  | [c1, c2] => [contributorInTextSortKey withLeadInit c1, contributorInTextSortKey false c2]
  | [c1, c2, c3] =>
    [contributorInTextSortKey withLeadInit c1,
     contributorInTextSortKey false c2,
     contributorInTextSortKey false c3]
  | c1 :: _ :: _ :: _ :: _ =>
    [contributorInTextSortKey withLeadInit c1, etAlSortMarker]

/-- Bibliography group creator key: full lead author (surname + initials + particle), co-author surnames / et al. -/
def bibCreatorGroupKey (r : CTRRecord) : List ContributorSortKey :=
  match r.creators with
  | [] => [creatorlessSortKey r]
  | [c1] => [contributorSortKey c1]
  | [c1, c2] => [contributorSortKey c1, contributorInTextSortKey false c2]
  | [c1, c2, c3] =>
    [contributorSortKey c1,
     contributorInTextSortKey false c2,
     contributorInTextSortKey false c3]
  | c1 :: _ :: _ :: _ :: _ =>
    [contributorSortKey c1, etAlSortMarker]

def makeSortKey (r : CTRRecord) : SortKey :=
  let titleFold := foldTitleSortChars r.title.renderSentenceCase.chars
  let creators :=
    if r.creators.isEmpty then [creatorlessSortKey r]
    else r.creators.map contributorSortKey
  { creatorKeys := creators
    dateRank := r.date.sortKey
    titleKey := titleFold }

/-- Section F comparator: creators (single before multi-author) -> date -> title. -/
def ctrCompareKey (k1 k2 : SortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpNatTriple k1.dateRank k2.dateRank) (cmpCharList k1.titleKey k2.titleKey))

/-- Strict total order comparator on distinct-ID records (Section F + RecordId tie-breaker). -/
def ctrCompareRecord (r1 r2 : CTRRecord) : Ordering :=
  lexOrd (ctrCompareKey (makeSortKey r1) (makeSortKey r2)) (cmpCharList r1.id.chars r2.id.chars)

def sortRecords (rs : List CTRRecord) : List CTRRecord :=
  mergeSort ctrCompareRecord rs

end CampCite.CTR13
