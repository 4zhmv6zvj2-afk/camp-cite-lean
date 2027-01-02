import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon
import CampCite.Vancouver.InText_Numbering

namespace CampCite.Vancouver.InText

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatDates
open CampCite.Vancouver.FormatCommon

structure IndexedItem where
  origIdx : Nat
  numOpt : Option Nat
  item : CitationItem
  prefixNorm : Option CleanText
  locNorm : Option CleanText
  suffixNorm : Option CleanText

def cmpOptClean (a b : Option CleanText) : Ordering :=
  match a, b with
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some x, some y => cmpCharList x.chars y.chars

def cmpBool (a b : Bool) : Ordering :=
  match a, b with
  | false, false | true, true => .eq
  | false, true => .lt
  | true, false => .gt

def cmpDedupKey (a b : IndexedItem) : Ordering :=
  lexOrd (cmpOptNat a.numOpt b.numOpt)
    (lexOrd (cmpCharList a.item.recordId.chars b.item.recordId.chars)
      (lexOrd (cmpBool a.item.suppressAuthor b.item.suppressAuthor)
        (lexOrd (cmpOptClean a.prefixNorm b.prefixNorm)
          (lexOrd (cmpOptClean a.locNorm b.locNorm)
            (cmpOptClean a.suffixNorm b.suffixNorm)))))

def sameDedupKey (a b : IndexedItem) : Bool :=
  cmpDedupKey a b == .eq

def dedupSortedItemsAux (prev : IndexedItem) (revAcc : List IndexedItem) :
    List IndexedItem → List IndexedItem
  | [] => (prev :: revAcc).reverse
  | cur :: rest =>
    if sameDedupKey prev cur then dedupSortedItemsAux prev revAcc rest
    else dedupSortedItemsAux cur (prev :: revAcc) rest

def indexItems (idx : VancouverDocIndex) : Nat → List CitationItem → List IndexedItem
  | _, [] => []
  | i, it :: rest =>
    let entry : IndexedItem :=
      { origIdx := i
        numOpt := idx.lookupNumber it.recordId
        item := it
        prefixNorm := Core.FormatNormalize.optTrimNonBlank it.prefixText
        locNorm := formatOptInTextLocatorVancouver it.locator
        suffixNorm := Core.FormatNormalize.optTrimNonBlank it.suffixText }
    entry :: indexItems idx (i + 1) rest

def prepareClusterItems (idx : VancouverDocIndex) (items : List CitationItem) :
    List IndexedItem :=
  let indexed := indexItems idx 0 items
  let sortedForDedup := mergeSort
    (fun a b => lexOrd (cmpDedupKey a b) (cmpNat a.origIdx b.origIdx))
    indexed
  let deduped := match sortedForDedup with
    | [] => []
    | first :: rest => dedupSortedItemsAux first [] rest
  mergeSort (fun a b => lexOrd (cmpOptNat a.numOpt b.numOpt) (cmpNat a.origIdx b.origIdx)) deduped

def bareNumber? (e : IndexedItem) : Option Nat :=
  if e.prefixNorm.isNone && e.locNorm.isNone && e.suffixNorm.isNone then e.numOpt
  else none

def formatSingleNumberedText (e : IndexedItem) : CleanText :=
  let numTxt := match e.numOpt with
    | some n => CleanText.ofNat n
    | none => ct "?"
  let withPref := match e.prefixNorm with
    | none => numTxt
    | some p => concatCleanLinear [p, ct " ", numTxt]
  let withLoc := match e.locNorm with
    | none => withPref
    | some l => concatCleanLinear [withPref, ct ", ", l]
  match e.suffixNorm with
  | none => withLoc
  | some s => concatCleanLinear [withLoc, ct ", ", s]

def emitRun (start finish count : Nat) : List CleanText :=
  if count >= 3 then [concatCleanLinear [CleanText.ofNat start, ct "-", CleanText.ofNat finish]]
  else if count == 2 then [CleanText.ofNat start, CleanText.ofNat finish]
  else [CleanText.ofNat start]

def collapseRunsGo (pending : Option (Nat × Nat × Nat)) : List IndexedItem → List CleanText
  | [] => match pending with
    | none => []
    | some (s, f, c) => emitRun s f c
  | e :: rest =>
    match bareNumber? e, pending with
    | some n, none => collapseRunsGo (some (n, n, 1)) rest
    | some n, some (s, f, c) =>
      if n == f + 1 then collapseRunsGo (some (s, n, c + 1)) rest
      else emitRun s f c ++ collapseRunsGo (some (n, n, 1)) rest
    | none, none => formatSingleNumberedText e :: collapseRunsGo none rest
    | none, some (s, f, c) =>
      emitRun s f c ++ formatSingleNumberedText e :: collapseRunsGo none rest

/-- Collapses only bare consecutive runs of 3+ numbered citations (`(1-3)`), leaving pairs (`(1,2)`) and decorated items intact. -/
def collapseNumberRuns (xs : List IndexedItem) : List CleanText :=
  collapseRunsGo none xs

def isPersonalCommItem (idx : VancouverDocIndex) (it : CitationItem) : Bool :=
  match idx.lookupRecord it.recordId with
  | some r => r.vancouverSection.isPersonalComm
  | none => false

private def formatPersonalCommCreator? : Contributor → Option CleanText
  | .person p =>
    let rawSurname := Title.trimCollapseClean p.surname
    if rawSurname.isEmpty then none
    else
      let p' : Person :=
        { p with
          surname := stripTrailingCommasClean rawSurname
          initials := stripTrailingCommasClean (Title.trimCollapseClean p.initials)
          particle := Core.FormatNormalize.optTrimNonBlank p.particle
          suffix := Core.FormatNormalize.optTrimNonBlank p.suffix }
      some (personVancouverFromNormalized p')
  | .organisation o =>
    let name := stripTrailingCommasClean (Title.trimCollapseClean o.name)
    if name.isEmpty then none else some name

def formatPersonalCommBody (r : VancouverRecord) (includeAuthor : Bool) : CleanText :=
  let authOpt :=
    if includeAuthor then
      let a := joinNamesVancouver r.hasEtAl (r.creators.filterMap formatPersonalCommCreator?)
      if a.isEmpty then none else some a
    else none
  let dateOpt := match r.date with
    | .noDate => none
    | ds => some (formatDateStatusVancouver ds)
  let noteOpt := (Core.FormatNormalize.optTrimNonBlank r.note).map stripStrayTrailingPeriod
    |>.bind (fun t => if t.isEmpty then none else some t)
  let parts := ([authOpt, some (ct "personal communication"), dateOpt, noteOpt]).filterMap id
  intercalateCleanLinear (ct ", ") parts

def formatPersonalCommItem (idx : VancouverDocIndex) (it : CitationItem)
    (includeAuthor : Bool) : CleanText :=
  let body := match idx.lookupRecord it.recordId with
    | some r => formatPersonalCommBody r includeAuthor
    | none => ct "personal communication"
  let pref := Core.FormatNormalize.optTrimNonBlank it.prefixText
  let suf := Core.FormatNormalize.optTrimNonBlank it.suffixText
  let withPref := match pref with
    | none => body
    | some p => concatCleanLinear [p, ct " ", body]
  match suf with
  | none => withPref
  | some s => concatCleanLinear [withPref, ct ", ", s]

def narrativeLeadText (r : VancouverRecord) : CleanText :=
  let authNames := (r.creators.map contributorNarrativeName).filter (fun n => !n.isEmpty)
  let names :=
    if !authNames.isEmpty then authNames
    else (r.editors.map contributorNarrativeName).filter (fun n => !n.isEmpty)
  match names with
  | [a] => if r.hasEtAl then CleanText.append a (ct " et al.") else a
  | [a, b] =>
    if r.hasEtAl then CleanText.append a (ct " et al.")
    else concatCleanLinear [a, ct " and ", b]
  | first :: _ :: _ :: _ => CleanText.append first (ct " et al.")
  | [] => renderTitleSentenceVancouver r.titlePreserveCase r.title

def renderNarrativeNumberedItem (idx : VancouverDocIndex) (e : IndexedItem) : CleanText :=
  let tag := concatCleanLinear [ct "(", formatSingleNumberedText e, ct ")"]
  if e.item.suppressAuthor then tag
  else
    match idx.lookupRecord e.item.recordId with
    | none => tag
    | some r =>
      let lead := narrativeLeadText r
      if lead.isEmpty then tag
      else concatCleanLinear [lead, ct " ", tag]

def renderNarrativePersonalComm (idx : VancouverDocIndex) (it : CitationItem) : CleanText :=
  let inner := formatPersonalCommItem idx it false
  let tag := concatCleanLinear [ct "(", inner, ct ")"]
  if it.suppressAuthor then tag
  else
    match idx.lookupRecord it.recordId with
    | none => tag
    | some r =>
      let lead := narrativeLeadText r
      if lead.isEmpty then tag
      else concatCleanLinear [lead, ct " ", tag]

def joinNarrativeTexts : List CleanText → CleanText
  | [] => CleanText.empty
  | [x] => x
  | [x, y] => concatCleanLinear [x, ct " and ", y]
  | xs =>
    match xs.reverse with
    | [] => CleanText.empty
    | [x] => x
    | last :: revInit =>
      concatCleanLinear [intercalateCleanLinear (ct ", ") revInit.reverse, ct ", and ", last]

def renderClusterText (idx : VancouverDocIndex) (c : CitationCluster) : CleanText :=
  let numberedRaw := c.items.filter (fun it => !isPersonalCommItem idx it)
  let commRaw := c.items.filter (isPersonalCommItem idx)
  let numbered := prepareClusterItems idx numberedRaw
  match c.mode with
  | .narrative =>
    let numTexts := numbered.map (renderNarrativeNumberedItem idx)
    let commTexts := commRaw.map (renderNarrativePersonalComm idx)
    joinNarrativeTexts (numTexts ++ commTexts)
  | .parenthetical | .quote =>
    let collapsed := collapseNumberRuns numbered
    let hasDecorated := numbered.any (fun e => (bareNumber? e).isNone)
    let numSep := if hasDecorated then ct "; " else ct ","
    let numGroup := intercalateCleanLinear numSep collapsed
    let commTexts := commRaw.map (fun it => formatPersonalCommItem idx it (!it.suppressAuthor))
    let allGroups := (if numGroup.isEmpty then [] else [numGroup]) ++ commTexts
    if allGroups.isEmpty then CleanText.empty
    else concatCleanLinear [ct "(", intercalateCleanLinear (ct "; ") allGroups, ct ")"]

def renderClusterWithIndex (idx : VancouverDocIndex) (c : CitationCluster) : RenderedCluster :=
  { id := c.id, content := renderPlainText (renderClusterText idx c) }

def renderClustersWithIndex (idx : VancouverDocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  clusters.map (renderClusterWithIndex idx)

end CampCite.Vancouver.InText
