import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books
import CampCite.CTR13.Sections.G02_Periodicals

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G17

def requireAccessedForDoi : G17Sub → Bool
  | .g17_1 | .g17_2 | .g17_3 | .g17_4 => true
  | .g17_5 | .g17_6 => false

private def joinNonEmptySpace (parts : List (Option CleanText)) : Option CleanText :=
  let ps := commaParts parts
  if ps.isEmpty then none
  else some (CleanText.intercalate (ct " ") ps)

private def standardTitle (r : CTRRecord) : CleanText :=
  let base := r.title.renderSentenceCase
  match r.identifier with
  | none => base
  | some id =>
    if id.isEmpty then base
    else if base.isEmpty then id
    else CleanText.concat [id, ct ": ", base]

private def formatStandard (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := standardTitle r
  let head := italicWorkHead listAll r suffix title
  let dot : List RefSegment := if title.isEmpty then [] else [.plain (periodOrEmpty title)]
  head ++ dot ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatPatent (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let dot : List RefSegment := if title.isEmpty then [] else [.plain (periodOrEmpty title)]
  let authority := joinNonEmptySpace [r.publisher, r.description, r.identifier]
  head ++ dot ++ optPlainClause authority ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatDataset (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [quotedTitle title, ct " ", yr, ct "."])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " ", quotedTitle title, ct "."])]
  head ++ availabilitySegments r.doi r.url r.accessedDate true

private def formatRfc (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let dot : List RefSegment := if title.isEmpty then [] else [.plain (periodOrEmpty title)]
  head ++ dot ++ optPlainClause r.identifier ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatEquation (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  if r.containerTitle.isSome then
    G02.format listAll .g2_1 r suffix
  else
    G01.format listAll .g1_1 r suffix

private def formatGraph (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let label := match r.description with
    | some d => if d.isEmpty then ct "graph" else d
    | none => ct "graph"
  let locOpt := r.locator.map Locator.renderInRef
  match r.containerTitle with
  | some c =>
    let title := r.title.renderSentenceCase
    articleHead listAll r suffix title ++
    [.italic c.render] ++
    commaTail [volumeIssueText r.volume r.issue, locOpt, some label] ++
    availabilitySegments r.doi r.url r.accessedDate false
  | none =>
    let title := r.title.renderSentenceCase
    let head := italicWorkHead listAll r suffix title
    let pubSeg : List RefSegment := match r.publisher with
      | some p => if p.isEmpty then [] else [.plain (CleanText.append (ct " ") p)]
      | none => []
    let dot : List RefSegment :=
      if title.isEmpty || pubSeg.isEmpty then [] else [.plain (periodOrEmpty title)]
    head ++ dot ++ pubSeg ++
    commaTail [locOpt, some label] ++
    availabilitySegments r.doi r.url r.accessedDate false

def format (listAll : Bool) (sub : G17Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g17_1 => formatStandard listAll r suffix
  | .g17_2 => formatPatent listAll r suffix
  | .g17_3 => formatDataset listAll r suffix
  | .g17_4 => formatRfc listAll r suffix
  | .g17_5 => formatEquation listAll r suffix
  | .g17_6 => formatGraph listAll r suffix

def diagnose (sub : G17Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required work title is missing." r.id]
    else []
  let missExtra := match sub with
    | .g17_1 | .g17_2 | .g17_4 =>
      if isMissingText r.identifier then
        [missingDiag "MISSING_IDENTIFIER"
          "Standard/patent/RFC entry should provide a document or reference number." r.id .warning]
      else []
    | .g17_3 =>
      if r.doi.isNone && r.url.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Research dataset (G17.3) should provide a DOI or URL." r.id .warning]
      else []
    | _ => []
  missTitle ++ missExtra

end G17

end CampCite.CTR13.Sections
