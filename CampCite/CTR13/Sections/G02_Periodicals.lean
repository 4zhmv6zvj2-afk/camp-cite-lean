import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G02

private def formatJournalArticle (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let artTitle := r.title.renderSentenceCase
  let contOpt := nonEmptyContainer r.containerTitle
  let journalSeg : List RefSegment := match contOpt with
    | none => []
    | some j => [.italic j.render]
  let metaParts : List CleanText :=
    (match volumeIssueText r.volume r.issue with | some vi => [vi] | none => []) ++
    (match nonEmpty r.series with | some s => [s] | none => []) ++
    (match r.locator with | some loc => [loc.renderInRef] | none => [])
  let hasBody := !journalSeg.isEmpty || !metaParts.isEmpty
  let head := articleHeadTerm listAll r suffix artTitle hasBody
  let bodyEnd : List RefSegment :=
    if metaParts.isEmpty then
      match contOpt with
      | some j => [.plain (periodOrEmpty j.render)]
      | none => []
    else
      let body := CleanText.intercalate (ct ", ") metaParts
      let lead := if journalSeg.isEmpty then ct "" else ct ", "
      [.plain (CleanText.concat [lead, body, periodOrEmpty body])]
  head ++ journalSeg ++ bodyEnd ++
  availabilitySegments r.doi r.url r.accessedDate false

private def advanceOnlineTag (r : CTRRecord) : CleanText :=
  match nonEmpty r.formatTag with
  | some t => t
  | none =>
    match r.date with
    | .inPress => ct "in press"
    | .forthcoming => ct "forthcoming"
    | .advanceOnline _ => ct "advance online publication"
    | _ => ct "preprint"

private def formatAdvanceOnline (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let artTitle := r.title.renderSentenceCase
  let contOpt := nonEmptyContainer r.containerTitle
  let journalSeg : List RefSegment := match contOpt with
    | none => []
    | some j => [.italic j.render]
  let sep := if journalSeg.isEmpty then ct "" else ct ", "
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", artTitle, ct "' ", yr, sep])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", artTitle, ct "'", sep])]
  let tag := advanceOnlineTag r
  -- CTR 13th G2.2: state version in parentheses and always include accessed date with URL or DOI.
  head ++ journalSeg ++ [.plain (CleanText.concat [ct " (", tag, ct ")."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

private def eventDayMonth (r : CTRRecord) : Option CleanText :=
  match r.eventDate with
  | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
  | none => dateStatusDayMonth r.date

private def journalOrPlaceholder (r : CTRRecord) : List RefSegment :=
  match r.containerTitle with
  | none => []
  | some j => [.italic j.render]

private def formatWholeJournalIssue (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let issueTitle := r.title.renderSentenceCase
  let vi := volumeIssueText r.volume r.issue
  let dm := eventDayMonth r
  if r.creators.isEmpty then
    let titleOpt := if issueTitle.isEmpty then none else some issueTitle
    let jSeg := journalOrPlaceholder r
    let yrLead := if jSeg.isEmpty then ct "" else ct " "
    jSeg ++ [.plain (CleanText.append yrLead yr)] ++
    commaTail [vi, titleOpt, dm] ++
    availabilitySegments r.doi r.url r.accessedDate true
  else
    let head :=
      if issueTitle.isEmpty then
        formatRefCreators listAll r.creators ++ [.plain (CleanText.concat [ct " ", yr, ct " "])]
      else
        articleHead listAll r suffix issueTitle
    head ++ journalOrPlaceholder r ++ commaTail [vi, dm] ++
    availabilitySegments r.doi r.url r.accessedDate true

private def formatSystematicReview (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := articleHead listAll r suffix r.title.renderSentenceCase
  let artNum : Option CleanText := match r.locator with
    -- CTR 13th G2.5: systematic reviews print bare article identifier (e.g. CD012345).
    | some (.articleNumber num) => if num.isEmpty then none else some num
    | some loc => some loc.renderInRef
    | none => r.identifier
  head ++ journalOrPlaceholder r ++ commaTail [r.issue, artNum] ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatMagazineArticle (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := articleHead listAll r suffix r.title.renderSentenceCase
  let innerParts := commaParts [r.issue, eventDayMonth r]
  let inner :=
    if innerParts.isEmpty then none
    else some (CleanText.intercalate (ct "; ") innerParts)
  let issueMeta : List RefSegment := match r.volume, inner with
    | some v, some ins =>
      if v.isEmpty then [.plain (CleanText.concat [ct " (", ins, ct ")"])]
      else [.plain (CleanText.concat [ct ", ", v, ct "(", ins, ct ")"])]
    | some v, none =>
      if v.isEmpty then [] else [.plain (CleanText.append (ct ", ") v)]
    | none, some ins => [.plain (CleanText.concat [ct " (", ins, ct ")"])]
    | none, none => []
  let locSeg : List RefSegment := match r.locator with
    | none => [.plain (ct ".")]
    | some loc => [.plain (CleanText.concat [ct ", ", loc.renderInRef, ct "."])]
  head ++ journalOrPlaceholder r ++ issueMeta ++ locSeg ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatNewspaper (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let dm := eventDayMonth r
  let edSeg := parenClause r.edition
  let locOpt := r.locator.map (fun l => l.renderInRef)
  let jSeg := journalOrPlaceholder r
  if r.title.isEmpty then
    let parts := commaParts [dm, locOpt]
    let tail : List RefSegment :=
      if parts.isEmpty then [.plain (ct ".")]
      else [.plain (CleanText.concat [ct " ", CleanText.intercalate (ct ", ") parts, ct "."])]
    let yrLead := if jSeg.isEmpty then ct "" else ct " "
    jSeg ++ [.plain (CleanText.append yrLead yr)] ++ edSeg ++ tail ++
    availabilitySegments r.doi r.url r.accessedDate true
  else if r.creators.isEmpty then
    let artTitle := r.title.renderSentenceCase
    let transSeg := translatedTitleSeg r.translatedTitle
    let parts := commaParts [dm, locOpt]
    let mid : List RefSegment :=
      if transSeg.isEmpty then
        if parts.isEmpty then [] else [.plain (ct ", ")]
      else if parts.isEmpty then transSeg
      else transSeg ++ [.plain (ct ". ")]
    let tail : List RefSegment :=
      if parts.isEmpty then [.plain (ct ".")]
      else [.plain (CleanText.concat [CleanText.intercalate (ct ", ") parts, ct "."])]
    let yrLead := if jSeg.isEmpty then ct "" else ct " "
    jSeg ++ [.plain (CleanText.concat [yrLead, yr, ct " '", artTitle, ct "'"])] ++
    mid ++ tail ++ optPlainClause r.description ++
    availabilitySegments r.doi r.url r.accessedDate true
  else
    let artTitle := r.title.renderSentenceCase
    let transSeg := translatedTitleSeg r.translatedTitle
    let parts := commaParts [dm, locOpt]
    let sep : List RefSegment :=
      if transSeg.isEmpty then [.plain (ct ", ")] else transSeg ++ [.plain (ct ". ")]
    let bodyTail : List RefSegment :=
      if !jSeg.isEmpty then
        sep ++ jSeg ++ edSeg ++ commaTail [dm, locOpt]
      else if !edSeg.isEmpty then
        transSeg ++ edSeg ++ commaTail [dm, locOpt]
      else if !parts.isEmpty then
        let body := CleanText.intercalate (ct ", ") parts
        sep ++ [.plain (CleanText.append body (periodOrEmpty body))]
      else
        transSeg ++ [.plain (ct ".")]
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", artTitle, ct "'"])] ++
    bodyTail ++
    optPlainClause r.description ++
    availabilitySegments r.doi r.url r.accessedDate true

private def comicIssueText (iss : Option CleanText) : Option CleanText :=
  match iss with
  | none => none
  | some i =>
    if i.isEmpty then none
    else if listHasPrefix i.chars ['n', 'o', '.'] then some i
    else some (CleanText.append (ct "no. ") i)

private def comicAvailability (r : CTRRecord) : List RefSegment :=
  match r.collectionName, r.doi, r.url with
  | some app, none, none =>
    if app.isEmpty then [] else serviceAvailableAt (some app) false r.accessedDate
  | _, _, _ => availabilitySegments r.doi r.url r.accessedDate true

private def formatComic (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let dm := eventDayMonth r
  let iss := comicIssueText r.issue
  let locOpt := r.locator.map (fun l => l.renderInRef)
  match r.containerTitle with
  | some _ =>
    let head := articleHead listAll r suffix r.title.renderSentenceCase
    head ++ journalOrPlaceholder r ++ commaTail [dm, iss, locOpt] ++ comicAvailability r
  | none =>
    let yr := yearParen r.date suffix
    let titleSeg : List RefSegment :=
      let t := r.title.renderSentenceCase
      if t.isEmpty then [] else [.italic t]
    let lead : List RefSegment :=
      if r.creators.isEmpty then titleSeg
      else formatRefCreators listAll r.creators ++ [.plain (ct " ")] ++ titleSeg
    let contrib := optPlainClause r.description
    let parts := commaParts [dm, iss, locOpt]
    let tail : List RefSegment :=
      if parts.isEmpty then [.plain (ct ".")]
      else [.plain (CleanText.concat [ct " ", CleanText.intercalate (ct ", ") parts, ct "."])]
    lead ++ contrib ++ [.plain (CleanText.append (ct " ") yr)] ++ tail ++ comicAvailability r

private def formatPressRelease (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let tag := match r.formatTag with
    | some t => if t.isEmpty then ct "Press release" else t
    | none => ct "Press release"
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'"])]
  let dateSeg : List RefSegment := match eventDayMonth r with
    | none => []
    | some dm => [.plain (CleanText.append (ct ", ") dm)]
  head ++ dateSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G02Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g2_1 => formatJournalArticle listAll r suffix
  | .g2_2 => formatAdvanceOnline listAll r suffix
  | .g2_3 => formatJournalArticle listAll r suffix
  | .g2_4 => formatWholeJournalIssue listAll r suffix
  | .g2_5 => formatSystematicReview listAll r suffix
  | .g2_6 => formatMagazineArticle listAll r suffix
  | .g2_7 => formatNewspaper listAll r suffix
  | .g2_8 => formatComic listAll r suffix
  | .g2_9 => formatPressRelease listAll r suffix

def requireAccessedForDoi : G02Sub → Bool
  | .g2_1 | .g2_3 | .g2_5 => false
  | .g2_2 | .g2_4 | .g2_6 | .g2_7 | .g2_8 | .g2_9 => true

def diagnose (sub : G02Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g2_1 | .g2_2 | .g2_3 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required article title is missing." r.id]
      else []
    let missJournal :=
      if isMissingContainer r.containerTitle then
        [missingDiag "MISSING_JOURNAL_TITLE" "Required journal title is missing." r.id]
      else []
    let missAvailG22 :=
      match sub with
      | .g2_2 =>
        if r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "Advance online / preprint article (G2.2) should provide a DOI or URL."
            r.id .warning]
        else []
      | _ => []
    missTitle ++ missJournal ++ missAvailG22
  | .g2_4 | .g2_7 =>
    if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required periodical title is missing." r.id]
    else []
  | .g2_5 | .g2_6 =>
    (if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required article or review title is missing." r.id]
     else []) ++
    (if isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required database or magazine title is missing." r.id]
     else [])
  | .g2_8 =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required comic or strip title is missing." r.id]
    else []
  | .g2_9 =>
    (if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required press release title is missing." r.id]
     else []) ++
    (if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_ONLINE_LOCATION"
        "Press release (G2.9) should provide a URL." r.id .warning]
     else [])

end G02

end CampCite.CTR13.Sections
