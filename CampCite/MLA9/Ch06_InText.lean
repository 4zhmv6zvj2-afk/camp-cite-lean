import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch05_Elements
import CampCite.MLA9.Ch06_Disambiguate

namespace CampCite.MLA9.InText

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.Ch05_Elements

private def isAttachingPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ';' || c == '.' || c == ':'

private def formatPrefix (pOpt : Option CleanText) : List MLASegment :=
  match pOpt with
  | none => []
  | some p =>
    if CleanText.isBlank p then []
    else if p.chars.getLast?.map isUnicodeWhitespace == some true then [.plain p]
    else [.plain (CleanText.append p (ct " "))]

private def formatSuffix (sOpt : Option CleanText) : List MLASegment :=
  match sOpt with
  | none => []
  | some s =>
    if CleanText.isBlank s then []
    else
      match s.chars.head? with
      | some c =>
        if isAttachingPunct c then [.plain s]
        else [.plain (CleanText.append (ct " ") s)]
      | none => []

/-- MLA 9th §§6.16–6.22: returns `(formattedLocator, needsCommaBeforeLocator)`. -/
def renderInTextLocatorMLA : Locator → CleanText × Bool
  | .single p => (CleanText.ofNat p, false)
  | .numericRange s f => (elidePageRange s f, false)
  | .alphaRange s f => (concatCleanLinear [s, enDashClean, f], false)
  | .roman v => (normalizeToEnDashes v, false)
  | .list ps => (intercalateCleanLinear (ct ", ") (ps.map normalizeToEnDashes), false)
  | .articleNumber num => (CleanText.append (ct "article ") num, true)
  | .para s none => (CleanText.append (ct "para. ") (CleanText.ofNat s), true)
  | .para s (some f) =>
    if f <= s then (CleanText.append (ct "para. ") (CleanText.ofNat s), true)
    else (concatCleanLinear [ct "paras. ", elidePageRange s f], true)
  | .statute pin => (pin, true)
  | .timestamp ts => (ts, true)
  | .actSceneLine act scene line => (concatCleanLinear [act, ct ".", scene, ct ".", line], true)
  | .custom text => (text, true)

def renderOptLocatorMLA (locOpt : Option Locator) : Option (CleanText × Bool) :=
  locOpt.bind fun l => if l.isValid then some (renderInTextLocatorMLA l) else none

private def shortTitleSegs (withTrailingComma : Bool) (r : MLARecord) : List MLASegment :=
  let st := shortTitleText r
  if st.isEmpty then []
  else if isEffectiveDescription r then
    [.plain (if withTrailingComma then CleanText.append st (ct ",") else st)]
  else if isStandaloneWork r then
    if withTrailingComma then [.italic st, .plain (ct ",")] else [.italic st]
  else
    [.plain (if withTrailingComma then quoteWithComma st else quotePlain st)]

private def attachLocator (leadSegs : List MLASegment) (leadIsQuotedTitle : Bool)
    (leadTitleRaw : Option CleanText) (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  match locOpt with
  | none => leadSegs
  | some (locTxt, needsComma) =>
    if leadSegs.isEmpty then [.plain locTxt]
    else if needsComma then
      if leadIsQuotedTitle then
        match leadTitleRaw with
        | some rawT => [.plain (quoteWithComma rawT), .plain (CleanText.append (ct " ") locTxt)]
        | none => leadSegs ++ [.plain (CleanText.append (ct ", ") locTxt)]
      else
        leadSegs ++ [.plain (CleanText.append (ct ", ") locTxt)]
    else
      leadSegs ++ [.plain (CleanText.append (ct " ") locTxt)]

private def renderAuthorTitleBody (idx : MLADocIndex) (r : MLARecord)
    (suppressAuthor : Bool) (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  let needsLocComma := (locOpt.map Prod.snd).getD false
  match idx.inTextAuthorLabel r with
  | some authLbl =>
    if suppressAuthor then
      if idx.needsTitleDisambig r then
        let st := shortTitleText r
        let isQuoted := !isEffectiveDescription r && !isStandaloneWork r
        attachLocator (shortTitleSegs false r) isQuoted (some st) locOpt
      else
        match locOpt with
        | some (locTxt, _) => [.plain locTxt]
        | none => []
    else if idx.needsTitleDisambig r then
      let st := shortTitleText r
      let isQuoted := !isEffectiveDescription r && !isStandaloneWork r
      let titlePart := shortTitleSegs (needsLocComma && isQuoted) r
      let head := [.plain (CleanText.append authLbl (ct ", "))] ++ titlePart
      match locOpt with
      | none => head
      | some (locTxt, true) =>
        if isQuoted then head ++ [.plain (CleanText.append (ct " ") locTxt)]
        else head ++ [.plain (CleanText.append (ct ", ") locTxt)]
      | some (locTxt, false) =>
        head ++ [.plain (CleanText.append (ct " ") locTxt)]
    else
      attachLocator [.plain authLbl] false none locOpt
  | none =>
    if suppressAuthor then
      match locOpt with
      | some (locTxt, _) => [.plain locTxt]
      | none => []
    else
      let st := shortTitleText r
      let isQuoted := !isEffectiveDescription r && !isStandaloneWork r
      if !st.isEmpty then
        attachLocator (shortTitleSegs false r) isQuoted (some st) locOpt
      else
        match r.url with
        | some u => attachLocator [.plain (formatUrlMLA u)] false none locOpt
        | none =>
          match r.doi with
          | some d => attachLocator [.plain (formatDoiMLA d)] false none locOpt
          | none =>
            match locOpt with
            | some (locTxt, _) => [.plain locTxt]
            | none => []

/-- MLA 9th §6.77: secondary citations render `qtd. in <secondaryAuthor> <locator>`. -/
private def renderQtdIn (idx : MLADocIndex) (secId : RecordId)
    (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  let pfx : List MLASegment := [.plain (ct "qtd. in ")]
  match idx.lookupRecord secId with
  | none =>
    let tail := attachLocator [.plain secId] false none locOpt
    pfx ++ tail
  | some secRec =>
    if secRec.mlaSection.isUnsupported then []
    else pfx ++ renderAuthorTitleBody idx secRec false locOpt

def renderParentheticalItem (idx : MLADocIndex) (item : CitationItem) : List MLASegment :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let locOpt := renderOptLocatorMLA item.locator
  let core : List MLASegment :=
    match idx.lookupRecord item.recordId with
    | none => attachLocator [.plain item.recordId] false none locOpt
    | some rec =>
      if rec.mlaSection.isUnsupported then []
      else
        match item.secondaryOf with
        | some secId => renderQtdIn idx secId locOpt
        | none => renderAuthorTitleBody idx rec item.suppressAuthor locOpt
  if core.isEmpty then []
  else pre ++ core ++ suf

private def narrativeLeadSegs (idx : MLADocIndex) (r : MLARecord) : List MLASegment :=
  match idx.inTextAuthorLabel r with
  | some authLbl => [.plain authLbl]
  | none =>
    let st := shortTitleText r
    if !st.isEmpty then shortTitleSegs false r
    else []

def renderNarrativeItem (idx : MLADocIndex) (item : CitationItem) : List MLASegment :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let locOpt := renderOptLocatorMLA item.locator
  match idx.lookupRecord item.recordId with
  | none =>
    let lead : List MLASegment := [.plain item.recordId]
    match locOpt with
    | some (locTxt, _) =>
      lead ++ [.plain (ct " (")] ++ pre ++ [.plain locTxt] ++ suf ++ [.plain (ct ")")]
    | none => lead
  | some rec =>
    if rec.mlaSection.isUnsupported then []
    else
      let lead : List MLASegment :=
        if item.suppressAuthor then [] else narrativeLeadSegs idx rec
      let inner : List MLASegment :=
        match item.secondaryOf with
        | some secId => renderQtdIn idx secId locOpt
        | none =>
          if idx.needsTitleDisambig rec && (idx.inTextAuthorLabel rec).isSome then
            let st := shortTitleText rec
            let isQuoted := !isEffectiveDescription rec && !isStandaloneWork rec
            attachLocator (shortTitleSegs false rec) isQuoted (some st) locOpt
          else
            match locOpt with
            | some (locTxt, _) => [.plain locTxt]
            | none => []
      let parenBody := pre ++ inner ++ suf
      if parenBody.isEmpty then lead
      else
        let parenPart : List MLASegment := [.plain (ct "(")] ++ parenBody ++ [.plain (ct ")")]
        if lead.isEmpty then parenPart
        else lead ++ [.plain (ct " ")] ++ parenPart

private def joinParentheticalItems : List (List MLASegment) → List MLASegment
  | [] => []
  | [x] => x
  | x :: xs => x ++ [.plain (ct "; ")] ++ joinParentheticalItems xs

private def joinNarrativeItems : List (List MLASegment) → List MLASegment
  | [] => []
  | [g] => g
  | [g1, g2] => g1 ++ [.plain (ct " and ")] ++ g2
  | g :: rest =>
    let rec go : List (List MLASegment) → List MLASegment
      | [] => []
      | [last] => [.plain (ct ", and ")] ++ last
      | mid :: more => [.plain (ct ", ")] ++ mid ++ go more
    g ++ go rest

private def isSupportedItem (idx : MLADocIndex) (item : CitationItem) : Bool :=
  match idx.lookupRecord item.recordId with
  | some rec => !rec.mlaSection.isUnsupported
  | none => true

def renderClusterWithIndex (idx : MLADocIndex) (cluster : CitationCluster) : RenderedCluster :=
  let supported := cluster.items.filter (isSupportedItem idx)
  let segs : List MLASegment :=
    if supported.isEmpty then []
    else
      match cluster.mode with
      | .narrative =>
        let groups := (supported.map (renderNarrativeItem idx)).filter (fun s => !s.isEmpty)
        joinNarrativeItems groups
      | .parenthetical | .quote =>
        let groups := (supported.map (renderParentheticalItem idx)).filter (fun s => !s.isEmpty)
        if groups.isEmpty then []
        else [.plain (ct "(")] ++ joinParentheticalItems groups ++ [.plain (ct ")")]
  { id := cluster.id, content := renderSegments segs }

def renderClustersWithIndex (idx : MLADocIndex) (clusters : List CitationCluster) :
    List RenderedCluster :=
  clusters.map (renderClusterWithIndex idx)

end CampCite.MLA9.InText
