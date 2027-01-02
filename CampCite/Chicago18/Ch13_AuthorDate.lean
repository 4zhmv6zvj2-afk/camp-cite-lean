import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText
import CampCite.Chicago18.FormatDates
import CampCite.Chicago18.FormatNames
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Sections.Ch14_Common
import CampCite.Chicago18.Sections.Ch14_PersonalAI

namespace CampCite.Chicago18.AuthorDate

open CampCite.Core
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.FormatDates
open CampCite.Chicago18.FormatNames
open CampCite.Chicago18.Sections.Ch14_Common

private def adAuthorSegs (r : Chicago18Record) : List ChicagoSegment :=
  let (leadCs, _) := effectiveLeadContributors r
  let authTxt := formatShortAuthors r.hasEtAl leadCs
  if !authTxt.isEmpty then [.plain authTxt]
  else
    let titleTxt := renderShortTitleText r
    if titleTxt.isEmpty then
      match r.containerTitle with
      | some c => if c.text.isEmpty then [] else [.italic c.text]
      | none => []
    else if usesItalicShortTitle r then [.italic titleTxt]
    else if r.chicagoSection == .ch14_statute then [.plain titleTxt]
    else [.plain (quotePlain titleTxt)]

private def adDateText (idx : ChicagoDocIndex) (r : Chicago18Record) : CleanText :=
  formatAdYearWithOriginal r.date r.originalDate (idx.suffixFor r.id)

private def formatParentheticalCore (idx : ChicagoDocIndex) (item : CitationItem)
    (r : Chicago18Record) : List ChicagoSegment :=
  if r.chicagoSection == .ch14_personal_comm then
    Sections.Ch14_PersonalAI.formatPersonalCommBody r
  else if r.chicagoSection == .ch14_generative_ai && !r.hasShareableLink then
    Sections.Ch14_PersonalAI.formatGenAIBody r
  else
    let authSegs := if item.suppressAuthor then [] else adAuthorSegs r
    let dateTxt := if item.suppressDate then CleanText.empty else adDateText idx r
    let s0 :=
      if dateTxt.isEmpty then authSegs
      else appendSpaceSegs authSegs [.plain dateTxt]
    addCommaPlain s0 (formatOptChicagoLocator item.locator)

private def formatParentheticalItem (idx : ChicagoDocIndex) (item : CitationItem) :
    List ChicagoSegment :=
  match idx.lookupRecord item.recordId with
  | none => []
  | some r =>
    if r.chicagoSection.isRefused then []
    else
      let core :=
        match item.secondaryOf.bind idx.lookupRecord with
        | some origRec =>
          let origAuth := adAuthorSegs origRec
          let origDate := adDateText idx origRec
          let origHead :=
            let h0 := if origDate.isEmpty then origAuth else appendSpaceSegs origAuth [.plain origDate]
            addCommaPlain h0 (formatOptChicagoLocator item.primaryLocator)
          let secCore := formatParentheticalCore idx item r
          if origHead.isEmpty then secCore
          else if secCore.isEmpty then origHead
          else appendCommaSegs origHead ([.plain (ct "quoted in ")] ++ secCore)
        | none => formatParentheticalCore idx item r
      if core.isEmpty then []
      else
        let s0 := match Core.FormatNormalize.optTrimNonBlank item.prefixText with
          | some pre => appendSpaceSegs [.plain pre] core
          | none => core
        match Core.FormatNormalize.optTrimNonBlank item.suffixText with
        | some suf => appendCommaSegs s0 [.plain suf]
        | none => s0

private def joinSemiSegs : List (List ChicagoSegment) → List ChicagoSegment
  | [] => []
  | [x] => x
  | x :: xs => x ++ [.plain (ct "; ")] ++ joinSemiSegs xs

private def formatNarrativeItem (idx : ChicagoDocIndex) (item : CitationItem) :
    List ChicagoSegment :=
  match idx.lookupRecord item.recordId with
  | none => []
  | some r =>
    if r.chicagoSection.isRefused then []
    else if r.chicagoSection == .ch14_personal_comm then
      let authTxt := formatNoteAuthors r.hasEtAl r.creators
      let desc := r.genre.getD (r.medium.getD (ct "personal communication"))
      let dateOpt := match r.date with
        | .noDate => none
        | ds => some (formatFullDateStatusChicago ds none)
      let inner := parenText? [some desc, dateOpt, r.note]
      let s0 : List ChicagoSegment := if authTxt.isEmpty then [] else [.plain authTxt]
      addSpacePlain s0 inner
    else if r.chicagoSection == .ch14_generative_ai && !r.hasShareableLink then
      let leadSegs := adAuthorSegs r
      let dateTxt := formatFullDateStatusChicago r.date none
      let inner := parenText? [some (ct "generative AI"), some dateTxt]
      addSpacePlain leadSegs inner
    else
      let authSegs := if item.suppressAuthor then [] else adAuthorSegs r
      let innerParts : List ChicagoSegment :=
        match item.secondaryOf.bind idx.lookupRecord with
        | some origRec =>
          let origDate := adDateText idx origRec
          let secCore := formatParentheticalCore idx { item with suppressAuthor := false } r
          let s0 : List ChicagoSegment := if origDate.isEmpty then [] else [.plain origDate]
          let s1 := addCommaPlain s0 (formatOptChicagoLocator item.primaryLocator)
          if s1.isEmpty then secCore
          else appendCommaSegs s1 ([.plain (ct "quoted in ")] ++ secCore)
        | none =>
          let dateTxt := if item.suppressDate then CleanText.empty else adDateText idx r
          let s0 : List ChicagoSegment := if dateTxt.isEmpty then [] else [.plain dateTxt]
          let s1 := addCommaPlain s0 (formatOptChicagoLocator item.locator)
          let s2 := match Core.FormatNormalize.optTrimNonBlank item.prefixText with
            | some pre => appendSpaceSegs [.plain pre] s1
            | none => s1
          match Core.FormatNormalize.optTrimNonBlank item.suffixText with
          | some suf => appendCommaSegs s2 [.plain suf]
          | none => s2
      if innerParts.isEmpty then authSegs
      else
        let parenSegs := [.plain (ct "(")] ++ innerParts ++ [.plain (ct ")")]
        appendSpaceSegs authSegs parenSegs

def renderClusterWithIndex (idx : ChicagoDocIndex) (c : CitationCluster) : RenderedCluster :=
  let segs : List ChicagoSegment :=
    match c.mode with
    | .narrative =>
      let parts := c.items.filterMap fun it =>
        let s := formatNarrativeItem idx it
        if s.isEmpty then none else some s
      joinSemiSegs parts
    | .parenthetical | .quote =>
      let parts := c.items.filterMap fun it =>
        let s := formatParentheticalItem idx it
        if s.isEmpty then none else some s
      if parts.isEmpty then []
      else [.plain (ct "(")] ++ joinSemiSegs parts ++ [.plain (ct ")")]
  { id := c.id
    content := renderSegments segs }

def renderClustersWithIndex (idx : ChicagoDocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  clusters.map (renderClusterWithIndex idx)

end CampCite.Chicago18.AuthorDate
