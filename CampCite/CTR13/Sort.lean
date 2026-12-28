import CampCite.Core
import CampCite.CTR13.Section

namespace CampCite.CTR13

open CampCite.Core

structure SortKey where
  creatorKeys : List (List Char)
  dateRank : Nat × Nat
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

def cmpNatPair (a b : Nat × Nat) : Ordering :=
  lexOrd (cmpNat a.1 b.1) (cmpNat a.2 b.2)

def makeSortKey (r : CTRRecord) : SortKey :=
  let titleFold := foldTitleSortChars r.title.renderSentenceCase.chars
  let creators :=
    if r.creators.isEmpty then [titleFold]
    else r.creators.map contributorSortKey
  { creatorKeys := creators
    dateRank := r.date.sortKey
    titleKey := titleFold }

/-- Section F comparator: creators (single before multi-author) -> date -> title. -/
def ctrCompareKey (k1 k2 : SortKey) : Ordering :=
  lexOrd (cmpCharListList k1.creatorKeys k2.creatorKeys)
    (lexOrd (cmpNatPair k1.dateRank k2.dateRank) (cmpCharList k1.titleKey k2.titleKey))

/-- Strict total order comparator on distinct-ID records (Section F + RecordId tie-breaker). -/
def ctrCompareRecord (r1 r2 : CTRRecord) : Ordering :=
  lexOrd (ctrCompareKey (makeSortKey r1) (makeSortKey r2)) (cmpCharList r1.id.chars r2.id.chars)

def insertRecord (r : CTRRecord) : List CTRRecord → List CTRRecord
  | [] => [r]
  | x :: xs =>
    match ctrCompareRecord r x with
    | .gt => x :: insertRecord r xs
    | _ => r :: x :: xs

def sortRecords : List CTRRecord → List CTRRecord
  | [] => []
  | r :: rs => insertRecord r (sortRecords rs)

def isSortedBy (cmp : CTRRecord → CTRRecord → Ordering) : List CTRRecord → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => (cmp r1 r2 != .gt) && isSortedBy cmp (r2 :: rest)

end CampCite.CTR13
