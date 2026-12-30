import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatNormalize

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
  if r.ctrSection == .g15 then
    let titleTxt := r.title.renderSentenceCase
    let idOpt := match r.identifier with
      | some id => if CleanText.isBlank id then none else some id
      | none => none
    match r.classifyUSLegal with
    | .case =>
      if !r.title.isEmpty && !CleanText.isBlank titleTxt then
        .title titleTxt false false
      else match idOpt with
        | some id => .title id false true
        | none => .none
    | .constitution =>
      let combined :=
        if !r.title.isEmpty && !CleanText.isBlank titleTxt then
          match idOpt with
          | some id => CleanText.concat [titleTxt, CleanText.mkClean " ", id]
          | none => titleTxt
        else idOpt.getD CleanText.empty
      if CleanText.isBlank combined then .none else .title combined false true
    | .statute | .regulation =>
      if !r.title.isEmpty && !CleanText.isBlank titleTxt then
        .title titleTxt false true
      else match idOpt with
        | some id => .title id false true
        | none => .none
  else
    let containerOpt : Option CleanText :=
      if r.ctrSection.isContainerLedWhenCreatorless then
        match FormatNormalize.optCleanContainer r.containerTitle with
        | some c => some c.render
        | none => none
      else none
    match containerOpt with
    | some c => .container c
    | none =>
      let titleTxt := FormatNormalize.stripMetaAndDotsClean r.title.renderSentenceCase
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

def etAlSortMarker : ContributorSortKey :=
  { primary := ['e', 't', ' ', 'a', 'l', '.'], secondary := [], tertiary := [] }

/-- In-text creator sort key: surname-first, article-stripped, omitting hidden co-author initials/names. -/
def inTextCreatorSortKey (withLeadInit : Bool) (r : CTRRecord) : List ContributorSortKey :=
  let cs := r.creators.map FormatNormalize.normalizeContributor
  match cs with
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
  let cs := r.creators.map FormatNormalize.normalizeContributor
  match cs with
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
    else r.creators.map (fun c => contributorSortKey (FormatNormalize.normalizeContributor c))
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
