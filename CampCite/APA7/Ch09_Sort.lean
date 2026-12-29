import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch11_Legal

namespace CampCite.APA7

open CampCite.Core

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

def apaDateSortKeyFor (fullDate : Bool) (legalYr : Option Nat) : DateStatus → APADateSortKey
  | .noDate =>
    match legalYr with
    | some y => { group := 1, year := y, month := 0, seasonRank := 0, day := 0, endYear := 0 }
    | none => { group := 0, year := 0, month := 0, seasonRank := 0, day := 0, endYear := 0 }
  | .published d | .advanceOnline d =>
    let sr := if fullDate then seasonToRank d.season else 0
    { group := 1
      year := d.year
      month := if fullDate then (if d.month.isNone && sr > 0 then 13 else d.month.getD 0) else 0
      seasonRank := sr
      day := if fullDate then d.day.getD 0 else 0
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

private def maxVolumeDigits : Nat := 18

private def parseFirstNat (cs : List Char) : Option Nat :=
  let rec collect (acc count : Nat) : List Char → Option Nat
    | [] => some acc
    | d :: ds =>
      if '0' <= d && d <= '9' then
        if count >= maxVolumeDigits then none
        else collect (acc * 10 + (d.toNat - '0'.toNat)) (count + 1) ds
      else some acc
  let rec skip : List Char → Option Nat
    | [] => none
    | c :: rest =>
      if '0' <= c && c <= '9' then collect (c.toNat - '0'.toNat) 1 rest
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

private def stripHandleSigilChars (cs : List Char) : List Char :=
  match cs with
  | '@' :: rest =>
    let body := rest.dropWhile isBlankChar
    if body.isEmpty then cs else body
  | 'u' :: '/' :: rest | 'U' :: '/' :: rest
  | 'r' :: '/' :: rest | 'R' :: '/' :: rest =>
    if rest.isEmpty then cs else rest
  | _ => cs

def apaContributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let p' := Core.FormatNormalize.normalizePerson p
    if p'.isMononym then
      { primary := foldSortChars (stripHandleSigilChars p'.surname.chars), secondary := [], tertiary := [] }
    else if p'.isStaticOrder then
      { primary := foldSortChars (FormatCommon.personRefNameAPA p').chars, secondary := [], tertiary := [] }
    else
      contributorSortKey (.person p')
  | .organisation o =>
    contributorSortKey (.organisation (Core.FormatNormalize.normalizeOrg o))

def recordTitleSortChars (r : APARecord) : List Char :=
  if r.apaSection.isLegal then
    let vt := Ch11_Legal.legalTitleVerbatim r
    if !vt.isEmpty then foldTitleSortChars vt.chars
    else match r.legalCitation with
      | some lc => foldTitleSortChars lc.chars
      | none => []
  else
    foldTitleSortChars (FormatCommon.renderTitleSentence r.titlePreserveCase r.title).chars

def creatorlessSortKey (r : APARecord) : ContributorSortKey :=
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

structure APASortKey where
  creatorKeys : List ContributorSortKey
  dateKey : APADateSortKey
  titleKey : List Char
  volumeKey : VolumeSortKey
  deriving DecidableEq, Repr

def makeAPASortKey (r : APARecord) : APASortKey :=
  let normCreators := (FormatMeta.effectiveCreators r).1
  let creators :=
    if normCreators.isEmpty then [creatorlessSortKey r]
    else normCreators.map apaContributorSortKey
  let legalYr := if r.apaSection.isLegal then Ch11_Legal.legalSortYear r else none
  { creatorKeys := creators
    dateKey := apaDateSortKeyFor r.apaSection.usesFullDate legalYr r.date
    titleKey := recordTitleSortChars r
    volumeKey := makeVolumeSortKey r.volume }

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
