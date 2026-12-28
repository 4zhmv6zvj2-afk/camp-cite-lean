import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G10a_Parliament_Statutes

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G10b

private def isWrappedParens (t : CleanText) : Bool :=
  match t.chars, t.chars.getLast? with
  | '(' :: _, some ')' => true
  | _, _ => false

private def formatParenPaper (listAll : Bool) (dotBefore : Bool) (r : CTRRecord)
    (suffix : Option Char) : List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let leadDot : CleanText :=
    if dotBefore then
      if r.creators.isEmpty then ct "." else periodOrEmpty r.title.renderSentenceCase
    else ct ""
  let idClause : List RefSegment := match nonEmpty r.identifier with
    | none =>
      if r.creators.isEmpty then [.plain (ct ".")]
      else [.plain (periodOrEmpty r.title.renderSentenceCase)]
    | some id =>
      let wrapped := if isWrappedParens id then id else CleanText.concat [ct "(", id, ct ")"]
      [.plain (CleanText.concat [leadDot, ct " ", wrapped, ct "."])]
  head ++ idClause ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatLegacyCase (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " "])]
  let reportSeg : List RefSegment := match r.containerTitle with
    | some c => [.italic c.render]
    | none => []
  head ++ reportSeg ++
  commaTail [nonEmpty r.volume, nonEmpty r.issue, r.locator.map Locator.renderInRef]

private def formatNeutralCase (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
  let courtSeg := optPlainClause r.identifier
  let db := match nonEmpty r.collectionName with
    | some s => some s
    | none => r.containerTitle.map ContainerTitle.render
  let dbSeg : List RefSegment := match db with
    | some d => [.plain (ct " "), .italic d, .plain (periodOrEmpty d)]
    | none => []
  head ++ courtSeg ++ dbSeg ++ availabilitySegments r.doi r.url r.accessedDate false

private def formatCaseAnalysis (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct "."])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'."])]
  let site := match nonEmpty r.collectionName with
    | some s => some s
    | none => r.containerTitle.map ContainerTitle.render
  let siteSeg : List RefSegment := match site with
    | some s => [.plain (ct " "), .italic s, .plain (periodOrEmpty s)]
    | none => []
  head ++ siteSeg ++ availabilitySegments r.doi r.url r.accessedDate false

def requireAccessedForDoi (_sub : G10Sub) : Bool := false

def format (listAll : Bool) (sub : G10Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g10_10 =>
    if (nonEmpty r.jurisdiction).isSome then
      G10a.format listAll .g10_5 r suffix
    else
      G10a.format listAll .g10_7a r suffix
  -- CTR 13th G10.11 includes a period before Law Commission paper numbers; G10.12/G10.14 omit it.
  | .g10_11 => formatParenPaper listAll true r suffix
  | .g10_12 => formatParenPaper listAll false r suffix
  | .g10_13a => formatLegacyCase r suffix
  | .g10_13b => formatNeutralCase r suffix
  | .g10_13c => formatCaseAnalysis listAll r suffix
  | .g10_14 => formatParenPaper listAll false r suffix
  | .g10_1 | .g10_2 | .g10_3a | .g10_3b | .g10_4 | .g10_5 | .g10_6
  | .g10_7a | .g10_7b | .g10_8 | .g10_8a | .g10_9a | .g10_9b | .g10_9c | .g10_9d => []

def diagnose (sub : G10Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g10_1 | .g10_2 | .g10_3a | .g10_3b | .g10_4 | .g10_5 | .g10_6
  | .g10_7a | .g10_7b | .g10_8 | .g10_8a | .g10_9a | .g10_9b | .g10_9c | .g10_9d => []
  | _ =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required legal report or case title is missing." r.id]
      else []
    let missReport :=
      match sub with
      | .g10_13a =>
        if isMissingContainer r.containerTitle then
          [missingDiag "MISSING_LAW_REPORT"
            "Law report case (G10.13a) requires a law report title." r.id]
        else []
      | .g10_13b =>
        if isMissingText r.identifier then
          [missingDiag "MISSING_NEUTRAL_CITATION"
            "Neutral-citation case (G10.13b) should provide court and case number." r.id .warning]
        else []
      | _ => []
    missTitle ++ missReport

end G10b

end CampCite.CTR13.Sections
