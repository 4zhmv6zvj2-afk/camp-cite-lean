import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G26

private def platformTag (r : CTRRecord) : CleanText :=
  match firstNonEmptyOpt r.medium r.formatTag with
  | some t => t
  | none => ct "Social media"

private def formatSocialSite (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let tag := platformTag r
  let head : List RefSegment :=
    if r.title.isEmpty then
      if r.creators.isEmpty then [.plain (yearParen r.date suffix)]
      else
        formatRefCreators listAll r.creators ++
        [.plain (CleanText.append (ct " ") (yearParen r.date suffix))]
    else
      italicWorkHead listAll r suffix r.title.renderSentenceCase
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

-- CTR 13th G26.2: no period follows `[Platform]` before the posted day/month and optional time.
private def formatSocialPost (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let postTitle := r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", postTitle, ct "' ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", postTitle, ct "'"])]
  let channelSeg : List RefSegment := match nonEmptyContainer r.containerTitle with
    | some ch => [.plain (ct ", "), .italic ch.render]
    | none => []
  let tag := platformTag r
  let dtParts := commaParts [dateStatusDayMonth r.date, r.eventDate]
  let dtSeg : List RefSegment :=
    if dtParts.isEmpty then [.plain (ct ".")]
    else
      let body := CleanText.intercalate (ct ", ") dtParts
      [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]
  head ++ channelSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]"])] ++
  dtSeg ++ availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G26Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g26_1 => formatSocialSite listAll r suffix
  | .g26_2 => formatSocialPost listAll r suffix

def requireAccessedForDoi (_ : G26Sub) : Bool := true

def diagnose (sub : G26Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    match sub with
    | .g26_2 =>
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required social media post title or text is missing." r.id]
      else []
    | .g26_1 =>
      if r.creators.isEmpty && r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Social media site requires an author or title." r.id]
      else []
  let missUrl :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_ONLINE_LOCATION"
        "Social media source (G26) should include a URL." r.id .warning]
    else []
  missTitle ++ missUrl

end G26

end CampCite.CTR13.Sections
