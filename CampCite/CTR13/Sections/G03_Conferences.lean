import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G03

private def eventDayMonth (r : CTRRecord) : Option CleanText :=
  match r.eventDate with
  | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
  | none => dateStatusDayMonth r.date

private def venueDateSentence (venue : Option CleanText) (evDate : Option CleanText) :
    List RefSegment :=
  let ps := commaParts [venue, evDate]
  if ps.isEmpty then []
  else
    let body := CleanText.intercalate (ct ", ") ps
    [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]

private def formatProceedings (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let titleDot : List RefSegment :=
    if r.creators.isEmpty then []
    else [.plain (periodOrEmpty r.title.renderSentenceCase)]
  head ++ titleDot ++ venueDateSentence r.venue r.eventDate ++
  publisherClause r.publisher none ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatPaper (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let contOpt := nonEmptyContainer r.containerTitle
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase contOpt.isSome
  let confSeg : List RefSegment := match contOpt with
    | none => []
    | some c => [.italic c.render, .plain (periodOrEmpty c.render)]
  let locOpt := r.locator.map (fun l => l.renderInRef)
  let pubAndLoc : List RefSegment := match nonEmpty r.publisher, locOpt with
    | some p, some l => [.plain (CleanText.concat [ct " ", p, ct ", ", l, periodOrEmpty l])]
    | some p, none => optPlainClause (some p)
    | none, some l => [.plain (CleanText.concat [ct " ", l, periodOrEmpty l])]
    | none, none => []
  head ++ confSeg ++ venueDateSentence r.venue r.eventDate ++ pubAndLoc ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatProceedingsInJournal (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let confParts := commaParts [some r.title.renderSentenceCase, r.venue, r.eventDate]
  let confText := CleanText.intercalate (ct ", ") confParts
  let jSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some j => [.italic j.render]
  let vi := volumeIssueText r.volume r.issue
  let locOpt := r.locator.map (fun l => l.renderInRef)
  -- CTR 13th G3.3: DOI example omits accessed date; URL still receives accessed date.
  [.plain (CleanText.concat [ct "'", confText, ct "' ", yr, ct " "])] ++
  jSeg ++ commaTail [vi, locOpt] ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatPaperInJournal (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let confInfo : Option CleanText :=
    match r.description with
    | some d => if d.isEmpty then none else some d
    | none =>
      let ps := commaParts [r.series, r.venue, r.eventDate]
      if ps.isEmpty then none
      else some (CleanText.append (ct "from ") (CleanText.intercalate (ct ", ") ps))
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'"])]
  let jSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some j => [.italic j.render]
  let vi := volumeIssueText r.volume r.issue
  let locOpt := r.locator.map (fun l => l.renderInRef)
  -- CTR 13th G3.4: DOI example omits accessed date; URL still receives accessed date.
  lead ++ parenClause confInfo ++ [.plain (ct ", ")] ++ jSeg ++ commaTail [vi, locOpt] ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatPoster (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let tag := match r.formatTag with
    | some t => if t.isEmpty then ct "Poster presentation" else t
    | none => ct "Poster presentation"
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " [", tag, ct "]. "])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "' [", tag, ct "]. "])]
  let evSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some e => [.italic e.render]
  lead ++ evSeg ++ commaTail [r.venue, eventDayMonth r] ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatLivePresentation (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let tag := match r.medium, r.formatTag with
    | some m, _ => if m.isEmpty then ct "Lecture" else m
    | none, some t => if t.isEmpty then ct "Lecture" else t
    | none, none => ct "Lecture"
  let lead : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " [", tag, ct "]. "])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "' [", tag, ct "]. "])]
  let evSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some e => [.italic e.render]
  lead ++ evSeg ++ commaTail [r.venue, eventDayMonth r]

def format (listAll : Bool) (sub : G03Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g3_1 => formatProceedings listAll r suffix
  | .g3_2 => formatPaper listAll r suffix
  | .g3_3 => formatProceedingsInJournal r suffix
  | .g3_4 => formatPaperInJournal listAll r suffix
  | .g3_5 => formatPoster listAll r suffix
  | .g3_6 => formatLivePresentation listAll r suffix

def requireAccessedForDoi : G03Sub → Bool
  | .g3_1 | .g3_2 | .g3_5 => true
  | .g3_3 | .g3_4 | .g3_6 => false

def diagnose (sub : G03Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required conference or paper title is missing." r.id]
    else []
  let missContainer :=
    match sub with
    | .g3_1 => []
    | _ =>
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_CONTAINER_TITLE"
          "Required conference proceedings, event, or journal title is missing." r.id]
      else []
  let missVenue :=
    if isMissingText r.venue then
      [missingDiag "MISSING_VENUE"
        "Conference location/venue is recommended for G3 entries." r.id .warning]
    else []
  missTitle ++ missContainer ++ missVenue

end G03

end CampCite.CTR13.Sections
