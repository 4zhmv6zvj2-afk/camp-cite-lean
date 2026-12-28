import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G08

private def versionEnd (tag : Option CleanText) : List RefSegment :=
  match tag with
  | none => [.plain (ct ".")]
  | some t =>
    if t.isEmpty then [.plain (ct ".")]
    else [.plain (CleanText.concat [ct " [", t, ct "]."])]

private def formatBookOrReport (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tail :=
    if r.creators.isEmpty && r.formatTag.isNone then []
    else versionEnd r.formatTag
  head ++ tail ++ optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatChapter (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let chTitle := r.title.renderSentenceCase
  let inEd : List RefSegment := match formatInBookEditors r.editors with
    | none => [.plain (ct ", in ")]
    | some eds => [.plain (CleanText.concat [ct ", in ", eds, ct ", "])]
  let bookSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some b => [.italic b.render]
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", chTitle, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", chTitle, ct "'"])]
  lead ++ inEd ++ bookSeg ++ versionEnd r.formatTag ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatConfPaper (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := articleHead listAll r suffix r.title.renderSentenceCase
  let confSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some c => [.italic c.render]
  let ps := commaParts [r.publisher, r.venue, r.eventDate]
  let metaSeg : List RefSegment :=
    if ps.isEmpty then []
    else [.plain (CleanText.append (ct ", ") (CleanText.intercalate (ct ", ") ps))]
  head ++ confSeg ++ metaSeg ++ versionEnd r.formatTag ++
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
  match r.containerTitle with
  | none =>
    -- CTR 13th G8.4: repository-only articles with DOI omit accessed date.
    lead ++ versionEnd r.formatTag ++
    availabilitySegments r.doi r.url r.accessedDate false
  | some j =>
    let vi := volumeIssueText r.volume r.issue
    let locOpt := r.locator.map (fun l => l.renderInRef)
    if r.volume.isSome || r.issue.isSome || r.locator.isSome then
      lead ++ versionEnd r.formatTag ++
      [.plain (ct " Published in "), .italic j.render] ++
      commaTail [vi, locOpt] ++
      availabilitySegments r.doi r.url r.accessedDate true
    else
      lead ++ [.plain (ct ". To be published in "), .italic j.render] ++
      versionEnd r.formatTag ++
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
      if r.containerTitle.isNone then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Required host book or conference title is missing." r.id]
      else []
    | _ => []
  let missVersion :=
    if r.formatTag.isNone then
      [missingDiag "MISSING_VERSION_TAG"
        "Repository items (G8) should specify the version read in formatTag." r.id .warning]
    else []
  missTitle ++ missContainer ++ missVersion

end G08

end CampCite.CTR13.Sections
