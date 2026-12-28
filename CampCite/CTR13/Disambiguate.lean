import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sort

namespace CampCite.CTR13

open CampCite.Core

/-- Record-level bibliography inclusion predicate (CTR 13th Section F / G1.12 / G32 / G33.1). -/
def includeInBibliography (r : CTRRecord) : Bool :=
  !r.inTextOnly && !r.ctrSection.isUnsupported

def leadPerson? (r : CTRRecord) : Option Person :=
  match r.creators with
  | .person p :: _ => some p
  | _ => none

/-- Lead-author initial disambiguation when two included works share surname & date but differ in initials. -/
def needsLeadInitial (records : List CTRRecord) (r : CTRRecord) : Bool :=
  match leadPerson? r with
  | none => false
  | some p1 =>
    let s1 := foldSortChars p1.surname.chars
    let i1 := foldSortChars p1.initials.chars
    let d1 := r.date.collisionKey
    records.any fun r2 =>
      includeInBibliography r2 &&
      match leadPerson? r2 with
      | none => false
      | some p2 =>
        foldSortChars p2.surname.chars == s1 &&
        r2.date.collisionKey == d1 &&
        foldSortChars p2.initials.chars != i1

def inTextCreatorKey (records : List CTRRecord) (r : CTRRecord) : List Char :=
  if r.creators.isEmpty then
    ['t', ':'] ++ foldTitleSortChars r.title.renderSentenceCase.chars
  else
    let withInit := needsLeadInitial records r
    let segs := FormatCommon.formatInTextCreators withInit r.creators
    foldSortChars (FormatCommon.renderSegments segs).plainChars

def collisionKey (records : List CTRRecord) (r : CTRRecord) : List Char × List Char :=
  (inTextCreatorKey records r, r.date.collisionKey)

def suffixChar (idx : Nat) : Char :=
  match idx with
  | 0 => 'a' | 1 => 'b' | 2 => 'c' | 3 => 'd' | 4 => 'e' | 5 => 'f'
  | 6 => 'g' | 7 => 'h' | 8 => 'i' | 9 => 'j' | 10 => 'k' | 11 => 'l'
  | 12 => 'm' | 13 => 'n' | 14 => 'o' | 15 => 'p' | 16 => 'q' | 17 => 'r'
  | 18 => 's' | 19 => 't' | 20 => 'u' | 21 => 'v' | 22 => 'w' | 23 => 'x'
  | 24 => 'y' | _ => 'z'

def cmpOptChar : Option Char → Option Char → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpChar a b

/-- Document-order list of cited record IDs (including secondary `cited in` targets). -/
def citedRecordIds (clusters : List CitationCluster) : List RecordId :=
  clusters.flatMap fun c =>
    c.items.flatMap fun item =>
      match item.secondaryOf with
      | some secId => [item.recordId, secId]
      | none => [item.recordId]

def indexOfId (rid : RecordId) : List RecordId → Option Nat
  | [] => none
  | x :: xs =>
    if x == rid then some 0
    else (indexOfId rid xs).map (fun n => n + 1)

def firstCitedIndex (clusters : List CitationCluster) (rid : RecordId) : Option Nat :=
  indexOfId rid (citedRecordIds clusters)

/-- CTR 13th E.same_year_same_author (PDF p. 56): first-cited-in-text precedes later-cited; uncited falls back to Section F order. -/
def cmpFirstCited (clusters : List CitationCluster) (r1 r2 : CTRRecord) : Ordering :=
  match firstCitedIndex clusters r1.id, firstCitedIndex clusters r2.id with
  | some i1, some i2 => lexOrd (cmpNat i1 i2) (ctrCompareRecord r1 r2)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => ctrCompareRecord r1 r2

def insertByFirstCited (clusters : List CitationCluster) (r : CTRRecord) :
    List CTRRecord → List CTRRecord
  | [] => [r]
  | x :: xs =>
    match cmpFirstCited clusters r x with
    | .gt => x :: insertByFirstCited clusters r xs
    | _ => r :: x :: xs

def sortByFirstCited (clusters : List CitationCluster) : List CTRRecord → List CTRRecord
  | [] => []
  | r :: rs => insertByFirstCited clusters r (sortByFirstCited clusters rs)

def sortedIncludedRecords (records : List CTRRecord) : List CTRRecord :=
  sortRecords (records.filter includeInBibliography)

def matchingGroup (records : List CTRRecord) (clusters : List CitationCluster)
    (key : List Char × List Char) : List CTRRecord :=
  sortByFirstCited clusters ((sortedIncludedRecords records).filter (fun r => collisionKey records r == key))

def indexOfRecordId (rid : RecordId) : List CTRRecord → Option Nat
  | [] => none
  | r :: rs =>
    if r.id == rid then some 0
    else (indexOfRecordId rid rs).map (fun n => n + 1)

/-- Assigns `a`, `b`, ... in first-cited-in-text order (falling back to Section F order for uncited works). -/
def assignYearSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (r : CTRRecord) : Option Char :=
  if !includeInBibliography r then
    none
  else
    let grp := matchingGroup records clusters (collisionKey records r)
    if grp.length <= 1 then
      none
    else
      match indexOfRecordId r.id grp with
      | some idx => some (suffixChar idx)
      | none => none

def lookupRecord? (records : List CTRRecord) (rid : RecordId) : Option CTRRecord :=
  records.find? (fun r => r.id == rid)

def suffixForRecordId (records : List CTRRecord) (clusters : List CitationCluster)
    (rid : RecordId) : Option Char :=
  match lookupRecord? records rid with
  | some r => assignYearSuffix records clusters r
  | none => none

/-- Bibliography comparator keeping `2024a` before `2024b` when first-cited order differs from title order. -/
def ctrCompareRecordWithSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (r1 r2 : CTRRecord) : Ordering :=
  let k1 := makeSortKey r1
  let k2 := makeSortKey r2
  lexOrd (cmpCharListList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpNatPair k1.dateRank k2.dateRank)
      (lexOrd (cmpOptChar (assignYearSuffix records clusters r1) (assignYearSuffix records clusters r2))
        (lexOrd (cmpCharList k1.titleKey k2.titleKey) (cmpCharList r1.id.chars r2.id.chars))))

def insertRecordWithSuffix (records : List CTRRecord) (clusters : List CitationCluster)
    (r : CTRRecord) : List CTRRecord → List CTRRecord
  | [] => [r]
  | x :: xs =>
    match ctrCompareRecordWithSuffix records clusters r x with
    | .gt => x :: insertRecordWithSuffix records clusters r xs
    | _ => r :: x :: xs

def sortRecordsWithSuffix (records : List CTRRecord) (clusters : List CitationCluster) :
    List CTRRecord → List CTRRecord
  | [] => []
  | r :: rs => insertRecordWithSuffix records clusters r (sortRecordsWithSuffix records clusters rs)

def sortedIncludedWithSuffix (records : List CTRRecord) (clusters : List CitationCluster) :
    List CTRRecord :=
  sortRecordsWithSuffix records clusters (records.filter includeInBibliography)

end CampCite.CTR13
