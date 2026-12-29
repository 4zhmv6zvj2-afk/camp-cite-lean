import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

namespace CampCite.HarvardAU

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

/-- UNSW Harvard date sort key: dated chronological (0) < undated `n.d.` (1) < `in press`/`forthcoming` (2). -/
structure UNSWDateSortKey where
  group : Nat
  year : Nat
  endYear : Nat
  deriving DecidableEq, Repr

def unswDateSortKey : DateStatus → UNSWDateSortKey
  | .published d | .advanceOnline d =>
    { group := 0, year := d.year, endYear := d.endYear.getD 0 }
  | .noDate =>
    { group := 1, year := 0, endYear := 0 }
  | .inPress =>
    { group := 2, year := 0, endYear := 0 }
  | .forthcoming =>
    { group := 2, year := 1, endYear := 0 }

def cmpUNSWDateSortKey (a b : UNSWDateSortKey) : Ordering :=
  lexOrd (cmpNat a.group b.group)
    (lexOrd (cmpNat a.year b.year) (cmpNat a.endYear b.endYear))

def unswContributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let p' := normalizePersonUNSW p
    if p'.isMononym then
      { primary := foldSortChars (stripHandleSigilChars p'.surname.chars), secondary := [], tertiary := [] }
    else if p'.isStaticOrder then
      { primary := foldSortChars p'.surname.chars, secondary := [], tertiary := [] }
    else
      let partKey := match p'.particle with
        | none => []
        | some part => foldSortChars part.chars
      { primary := foldSortChars p'.surname.chars
        secondary := foldSortChars (formatInitialsStacked p'.initials).chars
        tertiary := partKey }
  | .organisation o =>
    let o' := normalizeOrgUNSW o
    { primary := foldTitleSortChars o'.name.chars, secondary := [], tertiary := [] }

def recordTitleSortChars (r : HarvardAURecord) : List Char :=
  if r.harvardSection.isLegal then
    let t := renderTitleVerbatim r
    let src := if !t.isEmpty then t else r.legalCitation.getD CleanText.empty
    foldTitleSortChars src.chars
  else
    foldTitleSortChars (renderTitleMinimal r.titlePreserveCase r.title).chars

def unswRecordDateSortKey (r : HarvardAURecord) : UNSWDateSortKey :=
  let ds := effectiveBibDate r
  match ds with
  | .noDate =>
    if r.harvardSection.isLegal then
      match legalSortYear r with
      | some y => { group := 0, year := y, endYear := 0 }
      | none => unswDateSortKey .noDate
    else unswDateSortKey .noDate
  | other => unswDateSortKey other

def creatorlessSortKey (r : HarvardAURecord) : ContributorSortKey :=
  let tChars := recordTitleSortChars r
  if !tChars.isEmpty then
    { primary := tChars, secondary := [], tertiary := [] }
  else
    match r.url with
    | some u => { primary := foldSortChars u.raw.chars, secondary := [], tertiary := [] }
    | none =>
      match r.doi with
      | some d => { primary := foldSortChars d.raw.chars, secondary := [], tertiary := [] }
      | none => { primary := [], secondary := [], tertiary := [] }

structure UNSWSortKey where
  creatorKeys : List ContributorSortKey
  dateKey : UNSWDateSortKey
  titleKey : List Char
  deriving DecidableEq, Repr

def makeUNSWSortKey (r : HarvardAURecord) : UNSWSortKey :=
  let normCreators := (primaryCreators r).1
  let creators :=
    if normCreators.isEmpty then [creatorlessSortKey r]
    else normCreators.map unswContributorSortKey
  { creatorKeys := creators
    dateKey := unswRecordDateSortKey r
    titleKey := recordTitleSortChars r }

def unswCompareKey (k1 k2 : UNSWSortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpUNSWDateSortKey k1.dateKey k2.dateKey)
      (cmpCharList k1.titleKey k2.titleKey))

def unswCompareKeyed (a b : UNSWSortKey × HarvardAURecord) : Ordering :=
  lexOrd (unswCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)

def unswCompareRecord (r1 r2 : HarvardAURecord) : Ordering :=
  unswCompareKeyed (makeUNSWSortKey r1, r1) (makeUNSWSortKey r2, r2)

def sortRecords (rs : List HarvardAURecord) : List HarvardAURecord :=
  let keyed := rs.map fun r => (makeUNSWSortKey r, r)
  (mergeSort unswCompareKeyed keyed).map Prod.snd

end CampCite.HarvardAU
