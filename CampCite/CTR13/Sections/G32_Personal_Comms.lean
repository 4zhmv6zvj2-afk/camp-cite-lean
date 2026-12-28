import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G32

private def endsWithPrep (cs : List Char) : Bool :=
  let rev := cs.reverse
  listHasPrefix rev ['o', 't', ' '] || listHasPrefix rev ['h', 't', 'i', 'w', ' ']

private def mediumAndRecipient (r : CTRRecord) : Option CleanText :=
  let medOpt : Option CleanText :=
    match r.medium with
    | some m => if m.isEmpty then none else some m
    | none =>
      match r.description with
      | some d => if d.isEmpty then none else some d
      | none =>
        if r.title.isEmpty then none else some r.title.renderSentenceCase
  match medOpt, r.recipient with
  | some m, some rec =>
    if rec.isEmpty then some m
    else if endsWithPrep m.chars then some (CleanText.concat [m, ct " ", rec])
    else some (CleanText.concat [m, ct " to ", rec])
  | some m, none => some m
  | none, some rec =>
    if rec.isEmpty then none else some (CleanText.append (ct "Communication with ") rec)
  | none, none => none

def format (listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if r.creators.isEmpty then [.plain yr]
    else formatRefCreators listAll r.creators ++ [.plain (CleanText.append (ct " ") yr)]
  let parts := commaParts [mediumAndRecipient r, dateStatusDayMonth r.date]
  let tail : List RefSegment :=
    if parts.isEmpty then [.plain (ct ".")]
    else
      let body := CleanText.intercalate (ct ", ") parts
      [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]
  head ++ tail

def requireAccessedForDoi : Bool := false

def diagnose (r : CTRRecord) : List Diagnostic :=
  let missSender :=
    if r.creators.isEmpty then
      [missingDiag "MISSING_CREATOR" "Personal communication (G32) requires a sender." r.id]
    else []
  let missMed :=
    if isMissingText r.medium && isMissingText r.description && r.title.isEmpty then
      [missingDiag "MISSING_MEDIUM"
        "Personal communication (G32) should specify a medium." r.id .warning]
    else []
  let missRec :=
    if isMissingText r.recipient then
      [missingDiag "MISSING_RECIPIENT"
        "Personal communication (G32) should specify a recipient." r.id .warning]
    else []
  missSender ++ missMed ++ missRec

end G32

end CampCite.CTR13.Sections
