import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G29

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct "."])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'."])]
  let orgParts := commaParts [r.publisher, r.venue]
  let orgSeg : List RefSegment :=
    if orgParts.isEmpty then []
    else
      let body := CleanText.intercalate (ct ", ") orgParts
      [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]
  head ++ orgSeg ++ [.plain (ct " Unpublished.")]

def requireAccessedForDoi : Bool := false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required unpublished document title is missing." r.id]
    else []
  let missOrg :=
    if isMissingText r.publisher then
      [missingDiag "MISSING_PUBLISHER"
        "Unpublished document (G29) should specify an organisation." r.id .warning]
    else []
  missTitle ++ missOrg

end G29

end CampCite.CTR13.Sections
