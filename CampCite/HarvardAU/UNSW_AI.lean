import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_AI

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def aiAuthorYearHead (r : HarvardAURecord) (yearDisp : CleanText) :
    List UNSWSegment × Bool :=
  let (creators, roleOpt) := primaryCreators r
  if creators.isEmpty then ([], false)
  else
    let names := creators.map contributorRefNameUNSW
    let authText := joinRefAuthorsUNSW r.hasEtAl names
    if authText.isEmpty then ([], false)
    else
      match roleOpt with
      | some roleLbl =>
        ([.plain (CleanText.concat [authText, ct " (", roleLbl, ct "). ", yearDisp, ct ","])], true)
      | none =>
        let withDot := ensureTerminalPeriod [.plain authText]
        (withDot ++ [.plain (CleanText.concat [ct " ", yearDisp, ct ","])], true)

private def finishAiEntry (segs : List UNSWSegment) (r : HarvardAURecord) : List UNSWSegment :=
  match r.url with
  | some u =>
    let accOpt := r.accessedDate.bind fun d =>
      if d.isValid then some (formatAccessedDateUS d) else none
    match accOpt with
    | some acc => addCommaPlain segs (some (CleanText.concat [ct "Retrieved ", acc, ct ", from ", u.raw]))
    | none => addCommaPlain segs (some u.raw)
  | none => ensureTerminalPeriod segs

private def firstBracketLabel (r : HarvardAURecord) (defaultLabel : CleanText) : CleanText :=
  let fromGenre := r.genre.bind fun g =>
    let t := stripBracketsClean g
    if t.isEmpty then none else some t
  let fromDesc := r.descriptors.head?.bind fun d =>
    let t := stripBracketsClean d
    if t.isEmpty then none else some t
  capitalizeFirstChar (fromGenre.orElse (fun _ => fromDesc) |>.getD defaultLabel)

/-- UNSW Feb 2025 AI tool template: `OpenAI. 2025, *ChatGPT* [Large language model], Retrieved February 27, 2025, from https://...` -/
def formatAiTool (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := aiAuthorYearHead r yearDisp
  let title := renderTitleVerbatim r
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := match r.version.bind formatVersionUNSW? with
    | some ver => appendSpaceSegs s1 [.plain (CleanText.concat [ct "(", ver, ct ")"])]
    | none => s1
  let lbl := firstBracketLabel r (ct "Large language model")
  let s3 :=
    if lbl.isEmpty then s2
    else appendSpaceSegs s2 [.plain (CleanText.concat [ct "[", lbl, ct "]"])]
  finishAiEntry s3 r

/-- UNSW Feb 2025 specific AI chat template. -/
def formatAiChat (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := aiAuthorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let rawGenre := r.genre.bind fun g =>
    let t := stripBracketsClean g
    if t.isEmpty then none else some t
  let lbl := rawGenre.getD (ct "Generative AI chat")
  let s2 := appendSpaceSegs s1 [.plain (CleanText.concat [ct "[", lbl, ct "]"])]
  let modelOpt := r.containerTitle.bind fun c =>
    let t := stripStrayTrailingPeriod c.text
    if t.isEmpty then none else some t
  let s3 := addCommaItalic s2 modelOpt
  let s4 := addCommaPlain s3 (r.version.bind formatVersionUNSW?)
  let s5 := addCommaPlain s4 (formatDayMonthFromDateStatus r.date)
  finishAiEntry s5 r

def diagnoseAi (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required generative AI tool or chat title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_AI
