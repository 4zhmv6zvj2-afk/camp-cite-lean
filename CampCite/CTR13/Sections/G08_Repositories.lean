import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G08

private def versionEnd (prev : Option CleanText := none) (tag : Option CleanText) : List RefSegment :=
  match nonEmpty tag with
  | none =>
    match prev with
    | some p => [.plain (periodOrEmpty p)]
    | none => [.plain (ct ".")]
  | some t => [.plain (CleanText.concat [ct " [", t, ct "]."])]

private def formatBookOrReport (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tail :=
    if r.creators.isEmpty && (nonEmpty r.formatTag).isNone then []
    else versionEnd (if r.creators.isEmpty then none else some title) r.formatTag
  head ++ tail ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatChapter (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let chTitle := r.title.renderSentenceCase
  let contOpt := nonEmptyContainer r.containerTitle
  let inAndBook : List RefSegment := match formatInBookEditors r.editors, contOpt with
    | some eds, some b => [.plain (CleanText.concat [ct ", in ", eds, ct ", "]), .italic b.render]
    | none, some b => [.plain (ct ", in "), .italic b.render]
    | some eds, none => [.plain (CleanText.concat [ct ", in ", eds])]
    | none, none => []
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", chTitle, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", chTitle, ct "'"])]
  lead ++ inAndBook ++ versionEnd (contOpt.map ContainerTitle.render) r.formatTag ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatConfPaper (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let contOpt := nonEmptyContainer r.containerTitle
  let ps := commaParts [r.publisher, r.venue, r.eventDate]
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase
    (contOpt.isSome || !ps.isEmpty)
  let confSeg : List RefSegment := match contOpt with
    | none => []
    | some c => [.italic c.render]
  let metaSeg : List RefSegment :=
    if ps.isEmpty then []
    else
      let lead := if confSeg.isEmpty then ct "" else ct ", "
      [.plain (CleanText.append lead (CleanText.intercalate (ct ", ") ps))]
  let lastTxt : Option CleanText :=
    match ps.getLast? with
    | some x => some x
    | none => contOpt.map ContainerTitle.render
  head ++ confSeg ++ metaSeg ++
  (if confSeg.isEmpty && ps.isEmpty && (nonEmpty r.formatTag).isNone then []
   else versionEnd lastTxt r.formatTag) ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatRepoArticle (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'"])]
  match nonEmptyContainer r.containerTitle with
  | none =>
    -- CTR 13th G8.4: repository-only articles with DOI omit accessed date.
    lead ++ versionEnd none r.formatTag ++
    availabilitySegments r.doi r.url r.accessedDate false
  | some j =>
    let vi := volumeIssueText r.volume r.issue
    let locOpt := r.locator.map (fun l => l.renderInRef)
    if (nonEmpty r.volume).isSome || (nonEmpty r.issue).isSome || r.locator.isSome then
      lead ++ versionEnd none r.formatTag ++
      [.plain (ct " Published in "), .italic j.render] ++
      commaTail [vi, locOpt] ++
      availabilitySegments r.doi r.url r.accessedDate true
    else
      lead ++ [.plain (ct ". To be published in "), .italic j.render] ++
      versionEnd (some j.render) r.formatTag ++
      availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G08Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g8_1 => formatBookOrReport listAll r suffix
  | .g8_2 => formatChapter listAll r suffix
  | .g8_3 => formatConfPaper listAll r suffix
  | .g8_4 => formatRepoArticle listAll r suffix

def requireAccessedForDoi (sub : G08Sub) (r : CTRRecord) : Bool :=
  match sub with
  | .g8_1 | .g8_2 | .g8_3 => true
  | .g8_4 => r.containerTitle.isSome

def diagnose (sub : G08Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required repository item title is missing." r.id]
    else []
  let missContainer :=
    match sub with
    | .g8_2 | .g8_3 =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Required host book or conference title is missing." r.id]
      else []
    | _ => []
  let missVersion :=
    if isMissingText r.formatTag then
      [missingDiag "MISSING_VERSION_TAG"
        "Repository items (G8) should specify the version read in formatTag." r.id .warning]
    else []
  missTitle ++ missContainer ++ missVersion

end G08

end CampCite.CTR13.Sections
