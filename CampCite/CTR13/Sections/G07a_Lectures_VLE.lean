import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G07a

private def teachingDayMonth (r : CTRRecord) : Option CleanText :=
  match r.eventDate with
  | some d => if d.isEmpty then dateStatusDayMonth r.date else some d
  | none => dateStatusDayMonth r.date

private def institution (r : CTRRecord) : Option CleanText :=
  firstNonEmptyOpt r.publisher r.venue

private def taggedHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : String) (hTag : isCleanChars defaultTag.toList = true := by decide) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let tag := match firstNonEmptyOpt r.medium r.formatTag with
    | some t => t
    | none => ct defaultTag hTag
  if r.creators.isEmpty then
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct " [", tag, ct "]."])]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "' [", tag, ct "]."])]

private def moduleSeg (leadingSpace : Bool) (r : CTRRecord) : List RefSegment :=
  match nonEmptyContainer r.containerTitle with
  | none => []
  | some m =>
    if leadingSpace then [.plain (ct " "), .italic m.render, .plain (periodOrEmpty m.render)]
    else [.italic m.render, .plain (periodOrEmpty m.render)]

private def formatLecture (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : String) (includeAvail : Bool)
    (hTag : isCleanChars defaultTag.toList = true := by decide) : List RefSegment :=
  let avail :=
    if includeAvail then availabilitySegments r.doi r.url r.accessedDate true else []
  taggedHead listAll r suffix defaultTag hTag ++ moduleSeg true r ++
  optPlainClause (institution r) ++ optPlainClause (teachingDayMonth r) ++ avail

private def formatHandout (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let hasMod := (nonEmptyContainer r.containerTitle).isSome
  articleHeadTerm listAll r suffix r.title.renderSentenceCase hasMod ++ moduleSeg false r ++
  optPlainClause (institution r) ++ [.plain (ct " Unpublished.")]

private def formatVleNotes (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let hasMod := (nonEmptyContainer r.containerTitle).isSome
  articleHeadTerm listAll r suffix r.title.renderSentenceCase hasMod ++ moduleSeg false r ++
  optPlainClause (institution r) ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatSlides (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  taggedHead listAll r suffix "Presentation slides" (by decide) ++ moduleSeg true r ++
  optPlainClause (institution r) ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G07Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g7_1 => formatLecture listAll r suffix "Lecture" false (by decide)
  | .g7_2 => formatLecture listAll r suffix "Recorded lecture" true (by decide)
  | .g7_3 => formatHandout listAll r suffix
  | .g7_4 => formatVleNotes listAll r suffix
  | .g7_5 => formatSlides listAll r suffix
  | .g7_6 | .g7_7 | .g7_8 | .g7_9 | .g7_10 => []

def requireAccessedForDoi : G07Sub → Bool
  | .g7_2 | .g7_4 | .g7_5 => true
  | .g7_1 | .g7_3 | .g7_6 | .g7_7 | .g7_8 | .g7_9 | .g7_10 => false

def diagnose (sub : G07Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required teaching material title is missing." r.id]
      else []
    let missUrl :=
      match sub with
      | .g7_2 | .g7_4 | .g7_5 =>
        if r.url.isNone && r.doi.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "VLE/online teaching material should provide a URL." r.id .warning]
        else []
      | _ => []
    missTitle ++ missUrl
  | .g7_6 | .g7_7 | .g7_8 | .g7_9 | .g7_10 => []

end G07a

end CampCite.CTR13.Sections
