import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon

namespace CampCite.APA7.Ch10_Periodicals

open CampCite.Core
open CampCite.APA7.FormatCommon

private def formatArticleNumber (num : CleanText) : CleanText :=
  if listHasPrefix num.chars ['A', 'r', 't', 'i', 'c', 'l', 'e', ' '] then num
  else CleanText.append (ct "Article ") num

/-- APA 7th §10.1: journal pages omit `p.`/`pp.`; article numbers use `Article <num>`. -/
private def formatJournalLocator (artNum : Option CleanText) (loc : Option Locator) :
    Option CleanText :=
  match Core.FormatNormalize.optTrimNonBlank artNum with
  | some anum => some (formatArticleNumber anum)
  | none =>
    match loc with
    | none => none
    | some l =>
      if !l.isValid then none
      else
        match l with
        | .single p => some (CleanText.ofNat p)
        | .numericRange s f =>
          some (CleanText.concat [CleanText.ofNat s, enDashClean, CleanText.ofNat f])
        | .alphaRange s f => some (CleanText.concat [s, enDashClean, f])
        | .articleNumber num => some (formatArticleNumber num)
        | .roman v => some v
        | .list ps => some (CleanText.intercalate (ct ", ") ps)
        | other => some other.renderInRef

def titleBlock (r : APARecord) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  if titleTxt.isEmpty then []
  else
    let trans := match r.translatedTitle with
      | some tt => CleanText.concat [ct " [", tt, ct "]"]
      | none => CleanText.empty
    let desc := match r.descriptors with
      | some d => CleanText.concat [ct " [", d, ct "]"]
      | none => CleanText.empty
    let combined := CleanText.concat [titleTxt, trans, desc]
    [.plain (appendPeriodSafe combined)]

private def volumeIssueSegs (vol iss supp : Option CleanText) : List APASegment :=
  let parenContent : Option CleanText :=
    match iss, supp with
    | some i, some s => some (CleanText.concat [i, ct ", ", s])
    | some i, none => some i
    | none, some s => some s
    | none, none => none
  match vol, parenContent with
  | some v, some p => [.plain (ct ", "), .italic v, .plain (CleanText.concat [ct "(", p, ct ")"])]
  | some v, none => [.plain (ct ", "), .italic v]
  | none, some p => [.plain (CleanText.concat [ct ", (", p, ct ")"])]
  | none, none => []

def sourceBlock (r : APARecord) : List APASegment :=
  let journalSeg : List APASegment :=
    match r.containerTitle with
    | some c =>
      let jTxt := renderContainerTitle r.containerPreserveCase c
      if jTxt.isEmpty then [] else [.italic jTxt]
    | none => []
  let volIss := volumeIssueSegs r.volume r.issue r.supplement
  let pagesSeg : List APASegment :=
    match formatJournalLocator r.articleNumber r.locator with
    | some pg => [.plain (CleanText.append (ct ", ") pg)]
    | none => []
  let core := journalSeg ++ volIss ++ pagesSeg
  if core.isEmpty then []
  else appendTerminalPeriodSegs core

def format (r : APARecord) (suffix : Option Char) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.fullDateRef r.date suffix, ct ")."]
  let authors := formatRefAuthors r.creators
  let titleSegs := titleBlock r
  let head : List APASegment :=
    if authors.isEmpty then
      if titleSegs.isEmpty then [.plain dateParen]
      else titleSegs ++ [.plain (CleanText.append (ct " ") dateParen)]
    else
      let authTerm := appendPeriodSafe authors
      if titleSegs.isEmpty then
        [.plain (CleanText.concat [authTerm, ct " ", dateParen])]
      else
        [.plain (CleanText.concat [authTerm, ct " ", dateParen, ct " "])] ++ titleSegs
  let src := sourceBlock r
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let advancePart : List APASegment :=
    match r.date with
    | .advanceOnline _ => [.plain (ct " Advance online publication.")]
    | _ => []
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle
  head ++ srcPart ++ advancePart ++ avail ++ orig

def diagnose (r : APARecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required article title is missing." r.id]
    else []
  let dJournal :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_JOURNAL_TITLE" "Required journal title is missing." r.id]
    else []
  dTitle ++ dJournal

end CampCite.APA7.Ch10_Periodicals
