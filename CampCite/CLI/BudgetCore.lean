import CampCite.Core

namespace CampCite.CLI

open CampCite.Core

private def estJsonCharBytes (c : Char) : Nat :=
  let n := c.toNat
  if c == '"' || c == '\\' then 2
  else if n <= 0x7F then 1
  else if n <= 0x7FF then 2
  else if n <= 0xFFFF then 3
  else 4

def estJsonTextBytes (t : CleanText) : Nat :=
  t.chars.foldl (fun acc c => acc + estJsonCharBytes c) 0

def estOptTextBytes (ot : Option CleanText) : Nat :=
  (ot.map estJsonTextBytes).getD 0

def estPartialDateSeasonBytes (d : PartialDate) : Nat :=
  match d.season with
  | none => 0
  | some s =>
    s.chars.foldl (fun acc c => acc + if c == '-' then 3 else estJsonCharBytes c) 0

def estOptPartialDateSeasonBytes (od : Option PartialDate) : Nat :=
  (od.map estPartialDateSeasonBytes).getD 0

def estSeasonJsonBytes : DateStatus → Nat
  | .published d | .advanceOnline d => estPartialDateSeasonBytes d
  | _ => 0

def estCustomRolesJsonBytes (cs : List Contributor) : Nat :=
  cs.foldl (fun acc c => acc + match c with
    | .person { role := .custom lbl, .. } => estJsonTextBytes lbl + 4
    | _ => 0) 0

def estWorkTitleJsonBytes (wt : WorkTitle) : Nat :=
  let body := wt.tokens.foldl (fun acc tok =>
    acc + match tok with
      | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t =>
        estJsonTextBytes t) 0
  body + wt.tokens.length

def contributorsJsonBytes (cs : List Contributor) : Nat :=
  cs.foldl (fun acc c => acc + match c with
    | .person p =>
      estJsonTextBytes p.surname + estJsonTextBytes p.initials +
      estOptTextBytes p.givenName + (if p.givenName.isSome then 16 else 0) +
      estOptTextBytes p.particle + estOptTextBytes p.suffix + 12
    | .organisation o =>
      estJsonTextBytes o.name + estOptTextBytes o.shortName +
      estOptTextBytes o.parentName + 12) 0

private def itemExtraJsonBytes (isQuote : Bool) (it : CitationItem) : Nat :=
  let body :=
    estOptTextBytes it.prefixText +
    estOptTextBytes it.suffixText +
    (it.locator.map (fun l => estJsonTextBytes l.renderInText)).getD 0 +
    (it.primaryLocator.map (fun l => estJsonTextBytes l.renderInText)).getD 0
  let ridLen := estJsonTextBytes it.recordId
  let invalidLoc := match it.locator with
    | some l => if !l.isValid then ridLen + 160 else 0
    | none => 0
  let invalidPrimLoc := match it.primaryLocator with
    | some l => if !l.isValid then ridLen + 160 else 0
    | none => 0
  let hasValidLoc := match it.locator with
    | some l => l.isValid
    | none => false
  let quoteDiag := if isQuote && !hasValidLoc then ridLen + 192 else 0
  let selfSecDiag := if it.secondaryOf == some it.recordId then ridLen + 160 else 0
  2 * body + 96 + invalidLoc + invalidPrimLoc + quoteDiag + selfSecDiag

private def ieeeSecondaryDiagBytes (it : CitationItem) : Nat :=
  if it.secondaryOf.isSome then estJsonTextBytes it.recordId + 192 else 0

private def unknownIdJsonBytes (rid : RecordId) : Nat :=
  4 * estJsonTextBytes rid + 256

private def dedupMaxWeight : List (RecordId × Nat) → List (RecordId × Nat)
  | [] => []
  | [p] => [p]
  | (k1, w1) :: (k2, w2) :: rest =>
    if k1 == k2 then dedupMaxWeight ((k1, max (max w1 w2) (unknownIdJsonBytes k1)) :: rest)
    else (k1, w1) :: dedupMaxWeight ((k2, w2) :: rest)
termination_by xs => xs.length

def exceedsEstimatedOutputPairs (pairs : List (RecordId × Nat)) (bibBytes : Nat)
    (clusters : List CitationCluster) (maxEstBytes : Nat)
    (chargeUnsupSec : Bool := false)
    (secPairs : Option (List (RecordId × Nat)) := none) : Bool :=
  let buildTree (ps : List (RecordId × Nat)) :=
    let sorted := mergeSort (fun a b => cmpCharList a.1.chars b.1.chars) ps
    bstOfSorted (dedupMaxWeight sorted)
  let tree := buildTree pairs
  let secTree := match secPairs with
    | some sp => buildTree sp
    | none => tree
  let lookupWeight (t : BST (RecordId × Nat)) (rid : RecordId) : Nat :=
    match bstFind (fun k (p : RecordId × Nat) => cmpCharList k.chars p.1.chars) rid t with
    | some (_, w) => w
    | none => unknownIdJsonBytes rid
  let totalEst := clusters.foldl (fun acc c =>
    let isQuote := c.mode == .quote
    let clusterBase := estJsonTextBytes c.id + 48 + (if c.items.isEmpty then 160 else 0)
    c.items.foldl (fun acc2 it =>
      let secW := match it.secondaryOf with
        | some sid => lookupWeight secTree sid
        | none => 0
      let ieeeSecExtra := if chargeUnsupSec then ieeeSecondaryDiagBytes it else 0
      acc2 + lookupWeight tree it.recordId + secW + itemExtraJsonBytes isQuote it + ieeeSecExtra)
      (acc + clusterBase)) bibBytes
  totalEst > maxEstBytes

end CampCite.CLI
