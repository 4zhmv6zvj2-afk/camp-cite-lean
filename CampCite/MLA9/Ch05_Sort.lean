import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch05_Authors
import CampCite.MLA9.Ch05_Elements

namespace CampCite.MLA9

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.Ch05_Authors
open CampCite.MLA9.Ch05_Elements

/-- Local MLA contributor collation key using `p.givenName` (fallback `p.initials`). -/
def mlaContributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let p' := normalizePersonMLA p
    if p'.isMononym then
      { primary := foldSortChars p'.surname.chars, secondary := [], tertiary := [] }
    else if p'.isStaticOrder then
      { primary := foldSortChars (personInvertedMLA p').chars, secondary := [], tertiary := [] }
    else
      let partKey := match p'.particle with
        | some part => foldSortChars part.chars
        | none => []
      { primary := foldSortChars p'.surname.chars
        secondary := foldSortChars (personGivenOrInitials p').chars
        tertiary := partKey }
  | .organisation o =>
    let o' := normalizeOrgMLA o
    { primary := foldTitleSortChars (orgDisplayMLA o').chars
      secondary := []
      tertiary := [] }

def recordTitleSortChars (r : MLARecord) : List Char :=
  foldTitleSortChars (effectiveTitleText r).chars

def recordContainerSortChars (r : MLARecord) : List Char :=
  match r.containerTitle with
  | some c => foldTitleSortChars (renderContainerTitleMLA r.containerPreserveCase c).chars
  | none => []

private def stripAtChars : List Char → List Char
  | '@' :: rest => stripAtChars rest
  | cs => cs

def creatorlessSortKey (r : MLARecord) : ContributorSortKey :=
  let handleKey : List Char :=
    if r.mlaSection == .ch05_100_social then
      match r.handle with
      | some h => foldSortChars (stripAtChars (Title.trimCollapseClean h).chars)
      | none => []
    else []
  if !handleKey.isEmpty then
    { primary := handleKey, secondary := [], tertiary := [] }
  else
    let tChars := recordTitleSortChars r
    if !tChars.isEmpty then
      { primary := tChars, secondary := [], tertiary := [] }
    else
      match r.url with
      | some u => { primary := foldSortChars (formatUrlMLA u).chars, secondary := [], tertiary := [] }
      | none =>
        match r.doi with
        | some d => { primary := foldSortChars (formatDoiMLA d).chars, secondary := [], tertiary := [] }
        | none => { primary := [], secondary := [], tertiary := [] }

/-- MLA 9th §§5.123–5.125 sort key: author(s) with full given names, then title (ignoring A/An/The), container, date. -/
structure MLASortKey where
  creatorKeys : List ContributorSortKey
  titleKey : List Char
  containerKey : List Char
  dateKey : Nat × Nat × Nat
  deriving DecidableEq, Repr

def makeMLASortKey (r : MLARecord) : MLASortKey :=
  let auths := effectiveAuthors r
  let creators :=
    if auths.isEmpty then [creatorlessSortKey r]
    else auths.map mlaContributorSortKey
  { creatorKeys := creators
    titleKey := recordTitleSortChars r
    containerKey := recordContainerSortChars r
    dateKey := r.date.sortKey }

def mlaCompareKey (k1 k2 : MLASortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpCharList k1.titleKey k2.titleKey)
      (lexOrd (cmpCharList k1.containerKey k2.containerKey)
        (cmpNatTriple k1.dateKey k2.dateKey)))

def mlaCompareKeyed (a b : MLASortKey × MLARecord) : Ordering :=
  lexOrd (mlaCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)

def mlaCompareRecord (r1 r2 : MLARecord) : Ordering :=
  mlaCompareKeyed (makeMLASortKey r1, r1) (makeMLASortKey r2, r2)

def sortRecords (rs : List MLARecord) : List MLARecord :=
  let keyed := rs.map fun r => (makeMLASortKey r, r)
  (mergeSort mlaCompareKeyed keyed).map Prod.snd

/-- Strictly post-sort MLA 9th §§5.126–5.129 three-em-dash pass; resets on authorless entries. -/
def threeEmDashFlagsAux (prev : Option MLAAuthorGroupKey) :
    List MLARecord → List (MLARecord × Bool)
  | [] => []
  | r :: rest =>
    match effectiveAuthorKey r with
    | none => (r, false) :: threeEmDashFlagsAux none rest
    | some k =>
      let useDash := prev == some k
      (r, useDash) :: threeEmDashFlagsAux (some k) rest

def applyThreeEmDashFlags (ordered : List MLARecord) : List (MLARecord × Bool) :=
  threeEmDashFlagsAux none ordered

end CampCite.MLA9
