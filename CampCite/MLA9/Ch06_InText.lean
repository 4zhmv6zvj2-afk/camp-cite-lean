import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch06_Disambiguate

namespace CampCite.MLA9.InText

open CampCite.Core
open CampCite.MLA9.FormatText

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

private def metaIsQuoted (m : InTextMeta) : Bool :=
  !m.isDescription && !m.isStandalone

private def metaTitleSegs (withTrailingComma : Bool) (m : InTextMeta) : List MLASegment :=
  if m.shortTitle.isEmpty then []
  else if m.isDescription then
    [.plain (if withTrailingComma then CleanText.append m.shortTitle (ct ",") else m.shortTitle)]
  else if m.isStandalone then
    if withTrailingComma then [.italic m.shortTitle, .plain (ct ",")] else [.italic m.shortTitle]
  else
    [.plain (if withTrailingComma then quoteWithComma m.shortTitle else quotePlain m.shortTitle)]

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

private def attachMetaTitleLocator (m : InTextMeta)
    (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  attachLocator (metaTitleSegs false m) (metaIsQuoted m) (some m.shortTitle) locOpt

private def renderMetaBody (m : InTextMeta) (suppressAuthor : Bool)
    (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  let needsLocComma := (locOpt.map Prod.snd).getD false
  match m.authorLabel with
  | some authLbl =>
    if suppressAuthor then
      if m.needsTitle then attachMetaTitleLocator m locOpt
      else match locOpt with | some (locTxt, _) => [.plain locTxt] | none => []
    else if m.needsTitle then
      let isQuoted := metaIsQuoted m
      let titlePart := metaTitleSegs (needsLocComma && isQuoted) m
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
      match locOpt with | some (locTxt, _) => [.plain locTxt] | none => []
    else if !m.shortTitle.isEmpty then
      attachMetaTitleLocator m locOpt
    else
      match m.fallbackLoc with
      | some fb => attachLocator [.plain fb] false none locOpt
      | none => match locOpt with | some (locTxt, _) => [.plain locTxt] | none => []

/-- MLA 9th §6.77: secondary citations render `qtd. in <secondaryAuthor> <locator>`. -/
private def renderQtdIn (idx : MLADocIndex) (secId : RecordId)
    (locOpt : Option (CleanText × Bool)) : List MLASegment :=
  let pfx : List MLASegment := [.plain (ct "qtd. in ")]
  match idx.lookupInTextMeta secId with
  | none => pfx ++ attachLocator [.plain secId] false none locOpt
  | some secMeta =>
    if secMeta.isUnsupported then []
    else pfx ++ renderMetaBody secMeta false locOpt

def renderParentheticalItem (idx : MLADocIndex) (item : CitationItem) : List MLASegment :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let locOpt := renderOptLocatorMLA item.locator
  let core : List MLASegment :=
    match idx.lookupInTextMeta item.recordId with
    | none => attachLocator [.plain item.recordId] false none locOpt
    | some m =>
      if m.isUnsupported then []
      else
        match item.secondaryOf with
        | some secId => renderQtdIn idx secId locOpt
        | none => renderMetaBody m item.suppressAuthor locOpt
  if core.isEmpty then []
  else pre ++ core ++ suf

private def narrativeLeadSegs (m : InTextMeta) : List MLASegment :=
  match m.authorLabel with
  | some authLbl => [.plain authLbl]
  | none => metaTitleSegs false m

def renderNarrativeItem (idx : MLADocIndex) (item : CitationItem) : List MLASegment :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let locOpt := renderOptLocatorMLA item.locator
  match idx.lookupInTextMeta item.recordId with
  | none =>
    let lead : List MLASegment := [.plain item.recordId]
    match locOpt with
    | some (locTxt, _) =>
      lead ++ [.plain (ct " (")] ++ pre ++ [.plain locTxt] ++ suf ++ [.plain (ct ")")]
    | none => lead
  | some m =>
    if m.isUnsupported then []
    else
      let lead : List MLASegment := if item.suppressAuthor then [] else narrativeLeadSegs m
      let inner : List MLASegment :=
        match item.secondaryOf with
        | some secId => renderQtdIn idx secId locOpt
        | none =>
          if m.needsTitle && m.authorLabel.isSome then attachMetaTitleLocator m locOpt
          else match locOpt with | some (locTxt, _) => [.plain locTxt] | none => []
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
  match idx.lookupInTextMeta item.recordId with
  | some m => !m.isUnsupported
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
