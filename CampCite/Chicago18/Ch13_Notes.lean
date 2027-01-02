import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Sections.Ch14_Common
import CampCite.Chicago18.Sections.Ch14_Books
import CampCite.Chicago18.Sections.Ch14_Periodicals
import CampCite.Chicago18.Sections.Ch14_WebSocial
import CampCite.Chicago18.Sections.Ch14_PersonalAI
import CampCite.Chicago18.Sections.Ch14_Unpublished
import CampCite.Chicago18.Sections.Ch14_MediaRef
import CampCite.Chicago18.Sections.Ch14_LegalSecondary

namespace CampCite.Chicago18.Notes

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

def formatFullNoteNormalized (nr : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  match nr.chicagoSection with
  | .ch14_book => Sections.Ch14_Books.formatFullNoteBook nr pinpoint
  | .ch14_ebook => Sections.Ch14_Books.formatFullNoteEbook nr pinpoint
  | .ch14_edited_book => Sections.Ch14_Books.formatFullNoteEditedBook nr pinpoint
  | .ch14_book_chapter => Sections.Ch14_Books.formatFullNoteBookChapter nr pinpoint
  | .ch14_translated_book => Sections.Ch14_Books.formatFullNoteTranslatedBook nr pinpoint
  | .ch14_multivolume => Sections.Ch14_Books.formatFullNoteMultivolume nr pinpoint
  | .ch14_journal => Sections.Ch14_Periodicals.formatFullNoteJournal nr pinpoint
  | .ch14_magazine => Sections.Ch14_Periodicals.formatFullNoteMagazine nr pinpoint
  | .ch14_newspaper => Sections.Ch14_Periodicals.formatFullNoteNewspaper nr pinpoint
  | .ch14_book_review => Sections.Ch14_Periodicals.formatFullNoteBookReview nr pinpoint
  | .ch14_website => Sections.Ch14_WebSocial.formatFullNoteWebsite nr pinpoint
  | .ch14_blog => Sections.Ch14_WebSocial.formatFullNoteBlog nr pinpoint
  | .ch14_social => Sections.Ch14_WebSocial.formatFullNoteSocial nr pinpoint
  | .ch14_personal_comm => Sections.Ch14_PersonalAI.formatFullNotePersonalComm nr pinpoint
  | .ch14_generative_ai => Sections.Ch14_PersonalAI.formatFullNoteGenAI nr pinpoint
  | .ch14_thesis => Sections.Ch14_Unpublished.formatFullNoteThesis nr pinpoint
  | .ch14_conference_paper => Sections.Ch14_Unpublished.formatFullNoteConferencePaper nr pinpoint
  | .ch14_report => Sections.Ch14_Unpublished.formatFullNoteReport nr pinpoint
  | .ch14_audiovisual => Sections.Ch14_MediaRef.formatFullNoteAudiovisual nr pinpoint
  | .ch14_dataset_software => Sections.Ch14_MediaRef.formatFullNoteDatasetSoftware nr pinpoint
  | .ch14_encyclopedia => Sections.Ch14_MediaRef.formatFullNoteEncyclopedia nr pinpoint
  | .ch14_legal_case => Sections.Ch14_LegalSecondary.formatFullNoteLegalCase nr pinpoint
  | .ch14_statute => Sections.Ch14_LegalSecondary.formatFullNoteStatute nr pinpoint
  | .ch14_secondary => Sections.Ch14_LegalSecondary.formatFullNoteSecondary nr pinpoint
  | .explicitlyUnsupported _ => []

def formatFullNoteSegments (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  if r.chicagoSection.isRefused then []
  else formatFullNoteNormalized (FormatNormalize.normalizeRecord r) pinpoint

def formatShortNoteSegments (r : Chicago18Record) (pinpoint : Option Locator := none) :
    List ChicagoSegment :=
  if r.chicagoSection.isRefused then []
  else formatShortNote r pinpoint

def collectItemPositions (pos : Nat) : List CitationItem → List (RecordId × Nat) × Nat
  | [] => ([], pos)
  | it :: rest =>
    let (tail, nextPos) := collectItemPositions (pos + 1) rest
    ((it.recordId, pos) :: tail, nextPos)

def collectClusterPositions (pos : Nat) : List CitationCluster → List (RecordId × Nat)
  | [] => []
  | c :: cs =>
    let (cPairs, nextPos) := collectItemPositions pos c.items
    cPairs ++ collectClusterPositions nextPos cs

def collectCitedPositions (clusters : List CitationCluster) : List (RecordId × Nat) :=
  collectClusterPositions 0 clusters

def cmpIdPos (a b : RecordId × Nat) : Ordering :=
  lexOrd (cmpCharList a.1.chars b.1.chars) (cmpNat a.2 b.2)

/-- Static-BST first-occurrence map (`mergeSort` + `dedupFirstByKey` + `bstOfSorted`). -/
def buildFirstPosTree (clusters : List CitationCluster) : BST (RecordId × Nat) :=
  let pairs := collectCitedPositions clusters
  let sorted := mergeSort cmpIdPos pairs
  let deduped := dedupFirstByKey (fun p => p.1.chars) sorted
  bstOfSorted deduped

def lookupFirstPos (tree : BST (RecordId × Nat)) (rid : RecordId) : Option Nat :=
  (bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) rid.chars tree).map Prod.snd

def isFirstOccurrence (tree : BST (RecordId × Nat)) (rid : RecordId) (pos : Nat) : Bool :=
  match bstFind (fun k (e : RecordId × Nat) => cmpCharList k e.1.chars) rid.chars tree with
  | some (_, fp) => fp == pos
  | none => false

private def stripTrailingPeriodFromSeg (s : ChicagoSegment) : List ChicagoSegment :=
  let t := stripTrailingDotClean (segText s)
  if t.isEmpty then []
  else match s with
    | .plain _ => [.plain t]
    | .italic _ => [.italic t]

private def stripTrailingPeriodFromSegs : List ChicagoSegment → List ChicagoSegment
  | [] => []
  | [s] => stripTrailingPeriodFromSeg s
  | s :: rest =>
    let rest' := stripTrailingPeriodFromSegs rest
    if rest'.isEmpty then stripTrailingPeriodFromSeg s
    else s :: rest'

private def wrapItemAffixes (item : CitationItem) (body : List ChicagoSegment) :
    List ChicagoSegment :=
  let s0 := match Core.FormatNormalize.optTrimNonBlank item.prefixText with
    | some pre => appendSpaceSegs [.plain pre] body
    | none => body
  match Core.FormatNormalize.optTrimNonBlank item.suffixText with
  | some suf => appendCommaSegs s0 [.plain suf]
  | none => s0

private def renderNoteItem (idx : ChicagoDocIndex) (firstPosTree : BST (RecordId × Nat))
    (item : CitationItem) (pos : Nat) : List ChicagoSegment :=
  match idx.lookupRecord item.recordId with
  | none => []
  | some r =>
    let base :=
      match item.secondaryOf.bind idx.lookupRecord with
      | some origRec =>
        let origBody := stripTrailingPeriodFromSegs (formatFullNoteNormalized origRec item.primaryLocator)
        let secBody :=
          if isFirstOccurrence firstPosTree item.recordId pos then
            stripTrailingPeriodFromSegs (formatFullNoteNormalized r item.locator)
          else
            stripTrailingPeriodFromSegs (formatShortNoteSegments r item.locator)
        if origBody.isEmpty then secBody
        else if secBody.isEmpty then origBody
        else appendCommaSegs origBody ([.plain (ct "quoted in ")] ++ secBody)
      | none =>
        if isFirstOccurrence firstPosTree item.recordId pos then
          stripTrailingPeriodFromSegs (formatFullNoteNormalized r item.locator)
        else
          stripTrailingPeriodFromSegs (formatShortNoteSegments r item.locator)
    if base.isEmpty then []
    else wrapItemAffixes item base

private def joinNoteItemSegs : List (List ChicagoSegment) → List ChicagoSegment
  | [] => []
  | [x] => x
  | x :: xs => x ++ [.plain (ct "; ")] ++ joinNoteItemSegs xs

def renderClusterItemsNote (idx : ChicagoDocIndex) (firstPosTree : BST (RecordId × Nat))
    (pos : Nat) : List CitationItem → List (List ChicagoSegment) × Nat
  | [] => ([], pos)
  | it :: rest =>
    let segs := renderNoteItem idx firstPosTree it pos
    let (tail, nextPos) := renderClusterItemsNote idx firstPosTree (pos + 1) rest
    if segs.isEmpty then (tail, nextPos) else (segs :: tail, nextPos)

def renderNotesGo (idx : ChicagoDocIndex) (firstPosTree : BST (RecordId × Nat))
    (noteNum pos : Nat) : List CitationCluster → List RenderedNote
  | [] => []
  | c :: cs =>
    let (itemSegs, nextPos) := renderClusterItemsNote idx firstPosTree pos c.items
    let combined := ensureTerminalPeriod (joinNoteItemSegs itemSegs)
    let note : RenderedNote :=
      { number := noteNum
        clusterId := c.id
        content := renderSegments combined }
    note :: renderNotesGo idx firstPosTree (noteNum + 1) nextPos cs

def renderNotesWithIndex (idx : ChicagoDocIndex) (clusters : List CitationCluster) :
    List RenderedNote :=
  let firstPosTree := buildFirstPosTree clusters
  renderNotesGo idx firstPosTree 1 0 clusters

def renderSuperscriptCluster (noteNum : Nat) (c : CitationCluster) : RenderedCluster :=
  { id := c.id
    content := StyledText.normalize [{ style := .superscript, text := CleanText.ofNat noteNum }] }

def renderSuperscriptClustersGo (noteNum : Nat) : List CitationCluster → List RenderedCluster
  | [] => []
  | c :: cs => renderSuperscriptCluster noteNum c :: renderSuperscriptClustersGo (noteNum + 1) cs

def renderSuperscriptClusters (clusters : List CitationCluster) : List RenderedCluster :=
  renderSuperscriptClustersGo 1 clusters

end CampCite.Chicago18.Notes
