import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G22a

private def quotedNoCommaHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (title : CleanText) : List RefSegment :=
  let yr := yearParen r.date suffix
  if r.creators.isEmpty then
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " "])]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "', "])]

private def seriesEpisodeParts (r : CTRRecord) : List CleanText :=
  let first := firstNonEmptyOpt r.series r.volume
  commaParts [first, r.issue]

private def directorClause (r : CTRRecord) : Option CleanText :=
  match r.editors with
  | [] =>
    match r.description with
    | some d => if d.isEmpty then none else some d
    | none => none
  | es =>
    let names := es.map fun c => match c with
      | .person p => personInitialsFirst p
      | .organisation o => o.name
    some (CleanText.append (ct "Directed by ") (joinNamesAnd names))

private def mediumTagWithId (r : CTRRecord) (defaultTag : String)
    (hDef : isCleanChars defaultTag.toList = true := by decide) : CleanText :=
  let base := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct defaultTag hDef
  match r.identifier with
  | some ident =>
    if ident.isEmpty then base else CleanText.concat [base, ct ", ", ident]
  | none => base

private def onlineOrService (r : CTRRecord) : List RefSegment :=
  match r.doi, r.url with
  | none, none => serviceAvailableAt r.collectionName false r.accessedDate
  | _, _ => availabilitySegments r.doi r.url r.accessedDate true

private def broadcastDateTime (r : CTRRecord) : List CleanText :=
  commaParts [dateStatusDayMonth r.date, r.eventDate]

private def formatTvProgramme (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tagSeg := bracketTag (firstNonEmptyOpt r.formatTag r.medium)
  let sep : List RefSegment :=
    if !tagSeg.isEmpty then [.plain (ct ".")]
    else if !r.creators.isEmpty then [.plain (periodOrEmpty r.title.renderSentenceCase)]
    else []
  let tailParts := commaParts [r.publisher] ++ broadcastDateTime r
  let tail : List RefSegment :=
    if tailParts.isEmpty then []
    else [.plain (CleanText.concat [ct " ", CleanText.intercalate (ct ", ") tailParts, ct "."])]
  head ++ tagSeg ++ sep ++ tail

private def formatTvEpisode (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match r.containerTitle with
  | none => formatTvProgramme listAll r suffix
  | some seriesTitle =>
    let head := quotedNoCommaHead listAll r suffix r.title.renderSentenceCase
    let epParts := seriesEpisodeParts r
    let seriesTail : List RefSegment :=
      if epParts.isEmpty then [.plain (ct ".")]
      else [.plain (CleanText.concat [ct ", ", CleanText.intercalate (ct ", ") epParts, ct "."])]
    let chanSeg := optPlainClause r.publisher
    let dtParts := broadcastDateTime r
    let dtSeg : List RefSegment :=
      if dtParts.isEmpty then []
      else [.plain (CleanText.concat [ct " ", CleanText.intercalate (ct ", ") dtParts, ct "."])]
    head ++ [.italic seriesTitle.render] ++ seriesTail ++ chanSeg ++ dtSeg

private def formatTvDvd (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let epParts := seriesEpisodeParts r
  let epSeg : List RefSegment :=
    if epParts.isEmpty then []
    else [.plain (CleanText.append (ct ", ") (CleanText.intercalate (ct ", ") epParts))]
  let origSeg : List RefSegment :=
    match r.reprintNote with
    | some note =>
      if note.isEmpty then []
      else [.plain (CleanText.append (ct ". ") note)]
    | none => []
  let tag := mediumTagWithId r "DVD" (by decide)
  head ++ epSeg ++ origSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher

private def formatTvEpisodeDvd (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := quotedNoCommaHead listAll r suffix r.title.renderSentenceCase
  let seriesSeg : List RefSegment := match r.containerTitle with
    | some s => [.italic s.render]
    | none => []
  let epParts := seriesEpisodeParts r
  let epSeg : List RefSegment :=
    if epParts.isEmpty then []
    else [.plain (CleanText.append (ct ", ") (CleanText.intercalate (ct ", ") epParts))]
  let origSeg : List RefSegment :=
    match r.reprintNote with
    | some note =>
      if note.isEmpty then []
      else [.plain (CleanText.append (ct ". ") note)]
    | none => []
  let tag := mediumTagWithId r "DVD" (by decide)
  head ++ seriesSeg ++ epSeg ++ origSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher

private def formatStreamedTv (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let epParts := seriesEpisodeParts r
  let epSeg : List RefSegment :=
    if epParts.isEmpty then
      if r.creators.isEmpty then [.plain (ct ".")]
      else [.plain (periodOrEmpty title)]
    else
      let body := CleanText.intercalate (ct ", ") epParts
      [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]
  head ++ epSeg ++ optPlainClause r.publisher ++ onlineOrService r

private def formatStreamedTvEpisode (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := quotedNoCommaHead listAll r suffix r.title.renderSentenceCase
  let seriesSeg : List RefSegment := match r.containerTitle with
    | some s => [.italic s.render]
    | none => []
  let metaParts := seriesEpisodeParts r ++ commaParts [r.venue, dateStatusDayMonth r.date]
  let metaSeg : List RefSegment :=
    if metaParts.isEmpty then [.plain (ct ".")]
    else [.plain (CleanText.concat [ct ", ", CleanText.intercalate (ct ", ") metaParts, ct "."])]
  head ++ seriesSeg ++ metaSeg ++ optPlainClause r.publisher ++ onlineOrService r

private def formatFilmCinema (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let dirSeg := optPlainClause (directorClause r)
  let tag := mediumTagWithId r "Feature film" (by decide)
  head ++ dirSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher

private def formatFilmStreamed (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  head ++ optPlainClause (directorClause r) ++ onlineOrService r

private def formatFilmDvd (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let hasReissue := match r.reprintNote with
    | some n => !n.isEmpty
    | none => false
  -- CTR 13th G22.3c: reissue entries punctuate after the director before the bracketed medium.
  let dirSeg : List RefSegment :=
    match directorClause r with
    | none => []
    | some d =>
      if hasReissue then optPlainClause (some d)
      else [.plain (CleanText.append (ct " ") d)]
  let tag := mediumTagWithId r "DVD" (by decide)
  let reissueSeg := optPlainClause r.reprintNote
  head ++ dirSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  reissueSeg ++ optPlainClause r.publisher

def format (listAll : Bool) (sub : G22Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g22_1a => formatTvProgramme listAll r suffix
  | .g22_1b => formatTvEpisode listAll r suffix
  | .g22_1c => formatTvDvd listAll r suffix
  | .g22_1d => formatTvEpisodeDvd listAll r suffix
  | .g22_2a => formatStreamedTv listAll r suffix
  | .g22_2b => formatStreamedTvEpisode listAll r suffix
  | .g22_3a => formatFilmCinema listAll r suffix
  | .g22_3b => formatFilmStreamed listAll r suffix
  | .g22_3c => formatFilmDvd listAll r suffix
  | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 => []

def requireAccessedForDoi : G22Sub → Bool
  | .g22_2a | .g22_2b | .g22_3b => true
  | _ => false

def diagnose (sub : G22Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g22_1a | .g22_1b | .g22_1c | .g22_1d | .g22_2a | .g22_2b | .g22_3a | .g22_3b | .g22_3c =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required programme or film title is missing." r.id]
      else []
    let missContainer :=
      match sub with
      | .g22_1d | .g22_2b =>
        if isMissingContainer r.containerTitle then
          [missingDiag "MISSING_CONTAINER_TITLE" "Required series title is missing for episode." r.id]
        else []
      | _ => []
    let missService :=
      if requireAccessedForDoi sub && isMissingText r.collectionName && r.url.isNone && r.doi.isNone then
        [missingDiag "MISSING_STREAMING_SERVICE"
          "Streamed audiovisual work should specify a service name or URL." r.id .warning]
      else []
    missTitle ++ missContainer ++ missService
  | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 => []

end G22a

end CampCite.CTR13.Sections
