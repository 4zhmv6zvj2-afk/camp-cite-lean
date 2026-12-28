import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon

namespace CampCite.APA7

open CampCite.Core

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

def cmpCharListPair (a b : List Char × List Char) : Ordering :=
  lexOrd (cmpCharList a.1 b.1) (cmpCharList a.2 b.2)

def cmpOptChar : Option Char → Option Char → Ordering
  | none, none => .eq
  | some _, none => .lt
  | none, some _ => .gt
  | some a, some b => cmpChar a b

def cmpContributorSortKey (a b : ContributorSortKey) : Ordering :=
  lexOrd (cmpCharList a.primary b.primary)
    (lexOrd (cmpCharList a.secondary b.secondary) (cmpCharList a.tertiary b.tertiary))

def cmpContributorSortKeyList : List ContributorSortKey → List ContributorSortKey → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | k1 :: ks1, k2 :: ks2 =>
    lexOrd (cmpContributorSortKey k1 k2) (cmpContributorSortKeyList ks1 ks2)

/-- APA 7th §9.46 date sort key: `n.d.` (0) < dated chronological (1) < `in press`/`forthcoming` (2). -/
structure APADateSortKey where
  group : Nat
  year : Nat
  month : Nat
  seasonRank : Nat
  day : Nat
  endYear : Nat
  deriving DecidableEq, Repr

private def seasonToRank (sOpt : Option CleanText) : Nat :=
  match Core.FormatNormalize.optTrimNonBlank sOpt with
  | none => 0
  | some s =>
    match foldSortChars s.chars with
    | ['s', 'p', 'r', 'i', 'n', 'g'] => 1
    | ['s', 'u', 'm', 'm', 'e', 'r'] => 2
    | ['f', 'a', 'l', 'l'] | ['a', 'u', 't', 'u', 'm', 'n'] => 3
    | ['w', 'i', 'n', 't', 'e', 'r'] => 4
    | _ => 5

def apaDateSortKey : DateStatus → APADateSortKey
  | .noDate => { group := 0, year := 0, month := 0, seasonRank := 0, day := 0, endYear := 0 }
  | .published d | .advanceOnline d =>
    { group := 1
      year := d.year
      month := d.month.getD 0
      seasonRank := seasonToRank d.season
      day := d.day.getD 0
      endYear := d.endYear.getD 0 }
  | .inPress => { group := 2, year := 0, month := 0, seasonRank := 0, day := 0, endYear := 0 }
  | .forthcoming => { group := 2, year := 1, month := 0, seasonRank := 0, day := 0, endYear := 0 }

def cmpAPADateSortKey (a b : APADateSortKey) : Ordering :=
  lexOrd (cmpNat a.group b.group)
    (lexOrd (cmpNat a.year b.year)
      (lexOrd (cmpNat a.month b.month)
        (lexOrd (cmpNat a.seasonRank b.seasonRank)
          (lexOrd (cmpNat a.day b.day) (cmpNat a.endYear b.endYear)))))

structure VolumeSortKey where
  kind : Nat
  num : Nat
  text : List Char
  deriving DecidableEq, Repr

private def parseFirstNat (cs : List Char) : Option Nat :=
  let rec skip : List Char → Option Nat
    | [] => none
    | c :: rest =>
      if '0' <= c && c <= '9' then
        let rec collect (acc : Nat) : List Char → Nat
          | [] => acc
          | d :: ds =>
            if '0' <= d && d <= '9' then collect (acc * 10 + (d.toNat - '0'.toNat)) ds
            else acc
        some (collect (c.toNat - '0'.toNat) rest)
      else skip rest
  skip cs

def makeVolumeSortKey (vOpt : Option CleanText) : VolumeSortKey :=
  match Core.FormatNormalize.optTrimNonBlank vOpt with
  | none => { kind := 0, num := 0, text := [] }
  | some v =>
    match parseFirstNat v.chars with
    | some n => { kind := 1, num := n, text := foldSortChars v.chars }
    | none => { kind := 2, num := 0, text := foldSortChars v.chars }

def cmpVolumeSortKey (a b : VolumeSortKey) : Ordering :=
  lexOrd (cmpNat a.kind b.kind)
    (lexOrd (cmpNat a.num b.num) (cmpCharList a.text b.text))

def apaContributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let p' := Core.FormatNormalize.normalizePerson p
    if p'.isMononym then
      { primary := foldSortChars p'.surname.chars, secondary := [], tertiary := [] }
    else if p'.isStaticOrder then
      { primary := foldSortChars (FormatCommon.personRefNameAPA p').chars, secondary := [], tertiary := [] }
    else
      contributorSortKey (.person p')
  | .organisation o =>
    contributorSortKey (.organisation (Core.FormatNormalize.normalizeOrg o))

def creatorlessSortKey (r : APARecord) : ContributorSortKey :=
  let titleTxt := FormatCommon.renderTitleSentence r.titlePreserveCase r.title
  if !r.title.isEmpty && !CleanText.isBlank titleTxt then
    { primary := foldTitleSortChars titleTxt.chars, secondary := [], tertiary := [] }
  else
    match r.url with
    | some u => { primary := foldSortChars u.raw.chars, secondary := [], tertiary := [] }
    | none =>
      match r.doi with
      | some d => { primary := foldSortChars d.raw.chars, secondary := [], tertiary := [] }
      | none => { primary := [], secondary := [], tertiary := [] }

structure APASortKey where
  creatorKeys : List ContributorSortKey
  dateKey : APADateSortKey
  titleKey : List Char
  volumeKey : VolumeSortKey
  deriving DecidableEq, Repr

def makeAPASortKey (r : APARecord) : APASortKey :=
  let nr := FormatNormalize.normalizeRecord r
  let creators :=
    if nr.creators.isEmpty then [creatorlessSortKey nr]
    else nr.creators.map apaContributorSortKey
  let titleFold := foldTitleSortChars (FormatCommon.renderTitleSentence nr.titlePreserveCase nr.title).chars
  { creatorKeys := creators
    dateKey := apaDateSortKey nr.date
    titleKey := titleFold
    volumeKey := makeVolumeSortKey nr.volume }

def apaCompareKey (k1 k2 : APASortKey) : Ordering :=
  lexOrd (cmpContributorSortKeyList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpAPADateSortKey k1.dateKey k2.dateKey)
      (lexOrd (cmpCharList k1.titleKey k2.titleKey)
        (cmpVolumeSortKey k1.volumeKey k2.volumeKey)))

def apaCompareRecord (r1 r2 : APARecord) : Ordering :=
  lexOrd (apaCompareKey (makeAPASortKey r1) (makeAPASortKey r2)) (cmpCharList r1.id.chars r2.id.chars)

def sortRecords (rs : List APARecord) : List APARecord :=
  mergeSort apaCompareRecord rs

end CampCite.APA7
