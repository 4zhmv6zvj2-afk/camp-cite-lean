import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G27

def requireAccessedForDoi (_sub : G27Sub) : Bool := false

private def wrapParens (t : CleanText) : CleanText :=
  match t.chars, t.chars.getLast? with
  | '(' :: _, some ')' => t
  | _, _ => CleanText.concat [ct "(", t, ct ")"]

private def updateYearParen (r : CTRRecord) : Option CleanText :=
  (nonEmpty r.reprintNote).map wrapParens

private def quotedSubjectHead (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  if title.isEmpty then [.plain yr]
  else [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]

private def clauseWithUpdate (txt : Option CleanText) (upd : Option CleanText) : List RefSegment :=
  match nonEmpty txt, upd with
  | some t, some u => [.plain (CleanText.concat [ct " ", t, ct " ", u, ct "."])]
  | some t, none => [.plain (CleanText.concat [ct " ", t, periodOrEmpty t])]
  | none, some u => [.plain (CleanText.concat [ct " ", u, ct "."])]
  | none, none => []

private def italicClauseWithUpdate (txt : Option CleanText) (upd : Option CleanText) :
    List RefSegment :=
  match nonEmpty txt, upd with
  | some t, some u => [.plain (ct " "), .italic t, .plain (CleanText.concat [ct " ", u, ct "."])]
  | some t, none => [.plain (ct " "), .italic t, .plain (periodOrEmpty t)]
  | none, some u => [.plain (CleanText.concat [ct " ", u, ct "."])]
  | none, none => []

private def italicContainerOrDesc (r : CTRRecord) : List RefSegment :=
  match firstNonEmptyOpt (r.containerTitle.map ContainerTitle.render) r.description with
  | some t => [.plain (ct " "), .italic t, .plain (periodOrEmpty t)]
  | none => [.plain (ct ".")]

private def appendClausesWithUpdate (clauses : List (Option CleanText)) (upd : Option CleanText) :
    List RefSegment :=
  let ps := commaParts clauses
  match ps.reverse with
  | [] =>
    match upd with
    | some u => [.plain (CleanText.concat [ct " ", u, ct "."])]
    | none => []
  | last :: revInit =>
    let initSegs := revInit.reverse.flatMap (fun c => optPlainClause (some c))
    initSegs ++ clauseWithUpdate (some last) upd

private def formatGeneral (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let upd := updateYearParen r
  let avail := availabilitySegments r.doi r.url r.accessedDate false
  if r.creators.isEmpty && (nonEmptyContainer r.containerTitle).isSome then
    quotedSubjectHead r suffix ++
    italicContainerOrDesc r ++
    appendClausesWithUpdate [r.description, r.venue, r.publisher, r.identifier] upd ++
    avail
  else
    let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
    let tail := appendClausesWithUpdate [r.description, r.venue, r.publisher, r.identifier] upd
    let leadDot : List RefSegment :=
      if r.creators.isEmpty then
        if tail.isEmpty then [.plain (ct ".")] else []
      else [.plain (periodOrEmpty r.title.renderSentenceCase)]
    head ++ leadDot ++ tail ++ avail

private def formatCertificate (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let repo := firstNonEmptyOpt r.venue r.publisher
  quotedSubjectHead r suffix ++
  italicContainerOrDesc r ++
  appendClausesWithUpdate [r.identifier, repo] (updateYearParen r) ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatWill (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let repo := firstNonEmptyOpt r.venue r.publisher
  let tail := appendClausesWithUpdate [repo, r.identifier] (updateYearParen r)
  let leadDot : List RefSegment :=
    if r.creators.isEmpty then
      if tail.isEmpty then [.plain (ct ".")] else []
    else [.plain (periodOrEmpty r.title.renderSentenceCase)]
  head ++ leadDot ++ tail ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatCensus (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let repoId : Option CleanText :=
    match nonEmpty r.venue, nonEmpty r.identifier with
    | some v, some id => some (CleanText.concat [v, ct ": ", id])
    | some v, none => some v
    | none, some id => some id
    | none, none => none
  let locOpt : Option CleanText := match r.locator with
    | some l => if l.isValid then some l.renderInRef else none
    | none => none
  let refLine : Option CleanText :=
    match repoId, locOpt with
    | some base, some l => some (CleanText.concat [base, ct ", ", l])
    | some base, none => some base
    | none, some l => some l
    | none, none => none
  quotedSubjectHead r suffix ++
  italicContainerOrDesc r ++
  clauseWithUpdate refLine (updateYearParen r) ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatParishRegister (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let upd := updateYearParen r
  let hasTail := (nonEmpty r.venue).isSome || (nonEmpty r.identifier).isSome
  let regSeg :=
    if hasTail then
      italicClauseWithUpdate (r.containerTitle.map ContainerTitle.render) none ++
      appendClausesWithUpdate [r.venue, r.identifier] upd
    else
      italicClauseWithUpdate (r.containerTitle.map ContainerTitle.render) upd
  let descSeg := optPlainClause r.description
  let body := descSeg ++ regSeg
  let bodyOut := if body.isEmpty then [.plain (ct ".")] else body
  quotedSubjectHead r suffix ++ bodyOut ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatMilitaryRecord (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let pubTitle := match nonEmptyContainer r.containerTitle with
    | some c => [.plain (ct " "), .italic c.render, .plain (periodOrEmpty c.render)]
    | none => [.plain (ct ".")]
  quotedSubjectHead r suffix ++
  pubTitle ++
  appendClausesWithUpdate [r.publisher, r.description, r.identifier, r.venue] (updateYearParen r) ++
  availabilitySegments r.doi r.url r.accessedDate false

def format (listAll : Bool) (sub : G27Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g27_root => formatGeneral listAll r suffix
  | .g27_1 => formatCertificate r suffix
  | .g27_2 => formatWill listAll r suffix
  | .g27_3 => formatCensus r suffix
  | .g27_4 => formatParishRegister r suffix
  | .g27_5 => formatMilitaryRecord r suffix

def diagnose (sub : G27Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required genealogical record subject or title is missing." r.id]
    else []
  let extra := match sub with
    | .g27_root => []
    | .g27_1 | .g27_3 =>
      if isMissingContainer r.containerTitle && isMissingText r.description then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Genealogical certificate or census (G27.1/G27.3) should include a record description." r.id .warning]
      else []
    | .g27_2 =>
      if isMissingText r.venue && isMissingText r.publisher then
        [missingDiag "MISSING_VENUE"
          "Will (G27.2) should specify an archive or repository." r.id .warning]
      else []
    | .g27_4 | .g27_5 =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Parish register or military record (G27.4/G27.5) should specify a register or publication title." r.id .warning]
      else []
  missTitle ++ extra

end G27

end CampCite.CTR13.Sections
