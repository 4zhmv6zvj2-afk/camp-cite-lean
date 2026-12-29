import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G15

def requireAccessedForDoi : Bool := false

private def citWithLocator (isCase : Bool) (r : CTRRecord) : Option CleanText :=
  let locOpt : Option CleanText := match r.locator with
    | some l => if l.isValid then some l.renderInRef else none
    | none => none
  match nonEmpty r.identifier, locOpt with
  | some c, some l =>
    let sep := if isCase then ct ", " else ct " "
    some (CleanText.concat [c, sep, l])
  | some c, none => some c
  | none, some l => some l
  | none, none => none

private def parenTail (courtOpt : Option CleanText) (yearOpt : Option CleanText) : CleanText :=
  match courtOpt, yearOpt with
  | some c, some y => CleanText.concat [ct " (", c, ct " ", y, ct ")"]
  | some c, none => CleanText.concat [ct " (", c, ct ")"]
  | none, some y => CleanText.concat [ct " (", y, ct ")"]
  | none, none => CleanText.empty

private def dateOptForKind (kind : USLegalKind) (r : CTRRecord) (suffix : Option Char) :
    Option CleanText :=
  match r.date with
  | .noDate =>
    match kind with
    | .constitution => if suffix.isSome then some (r.date.withSuffix suffix) else none
    | _ =>
      if suffix.isSome || (nonEmpty r.identifier).isNone then some (r.date.withSuffix suffix)
      else none
  | _ => some (r.date.withSuffix suffix)

-- CTR 13th G15 delegates US legal material to The Bluebook (21st ed.) / Cornell LII.
def format (_listAll : Bool) (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let kind := r.classifyUSLegal
  let title := r.title.renderSentenceCase
  let citOpt := citWithLocator (kind == .case) r
  let courtOpt := firstNonEmptyOpt r.venue r.jurisdiction
  let yrOpt := dateOptForKind kind r suffix
  let paren := parenTail courtOpt yrOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate false
  match kind with
  | .case =>
    let head : List RefSegment :=
      if !title.isEmpty then
        match citOpt with
        | some c => [.italic title, .plain (CleanText.concat [ct ", ", c, paren, ct "."])]
        | none =>
          if paren.isEmpty then [.italic title, .plain (periodOrEmpty title)]
          else [.italic title, .plain (CleanText.append paren (ct "."))]
      else
        match citOpt with
        | some c => [.plain (CleanText.concat [c, paren, ct "."])]
        | none => []
    head ++ avail
  | .constitution =>
    let base : CleanText :=
      if !title.isEmpty then
        match citOpt with
        | some c => CleanText.concat [title, ct " ", c]
        | none => title
      else citOpt.getD CleanText.empty
    if base.isEmpty then avail
    else
      let full := CleanText.append base paren
      [.plain (CleanText.append full (periodOrEmpty full))] ++ avail
  | .statute | .regulation =>
    let base : CleanText :=
      if !title.isEmpty then
        match citOpt with
        | some c => CleanText.concat [title, ct ", ", c]
        | none => title
      else citOpt.getD CleanText.empty
    if base.isEmpty then avail
    else
      let full := CleanText.append base paren
      [.plain (CleanText.append full (periodOrEmpty full))] ++ avail

def diagnose (r : CTRRecord) : List Diagnostic :=
  if r.title.isEmpty && isMissingText r.identifier then
    [missingDiag "MISSING_TITLE" "US legal material (G15) requires a title or legal citation." r.id]
  else if isMissingText r.identifier then
    [missingDiag "MISSING_LEGAL_CITATION"
      "US legal material (G15) should include a Bluebook legal citation in identifier." r.id .warning]
  else []

end G15

end CampCite.CTR13.Sections
