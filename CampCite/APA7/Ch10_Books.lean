import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon

namespace CampCite.APA7.Ch10_Books

open CampCite.Core
open CampCite.APA7.FormatCommon

private def formatBookVolume (v : CleanText) : CleanText :=
  if listHasPrefix v.chars ['V', 'o', 'l', '.'] || listHasPrefix v.chars ['V', 'o', 'l', 's', '.'] then v
  else CleanText.append (ct "Vol. ") v

def bookParenthetical (r : APARecord) : Option CleanText :=
  let edGroup : Option CleanText :=
    let names := r.editors.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
    if names.isEmpty then none
    else
      let lbl := if names.length > 1 then ct ", Eds." else ct ", Ed."
      some (CleanText.append (joinNaturalNamesAPA names) lbl)
  let trGroup : Option CleanText :=
    let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
    if names.isEmpty then none
    else some (CleanText.append (joinNaturalNamesAPA names) (ct ", Trans."))
  let edVolParts : List CleanText :=
    [r.edition, r.volume.map formatBookVolume].filterMap id
  let edVolGroup : Option CleanText :=
    if edVolParts.isEmpty then none
    else some (CleanText.intercalate (ct ", ") edVolParts)
  let groups := [edGroup, trGroup, edVolGroup].filterMap id
  if groups.isEmpty then none
  else some (CleanText.intercalate (ct "; ") groups)

def titleAndMetaSegs (r : APARecord) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  if titleTxt.isEmpty then []
  else
    let parenSeg : List APASegment := match bookParenthetical r with
      | some p => [.plain (CleanText.concat [ct " (", p, ct ")"])]
      | none => []
    let transSeg : List APASegment := match r.translatedTitle with
      | some tt => [.plain (CleanText.concat [ct " [", tt, ct "]"])]
      | none => []
    let descSeg : List APASegment := match r.descriptors with
      | some d => [.plain (CleanText.concat [ct " [", d, ct "]"])]
      | none => []
    appendTerminalPeriodSegs ([.italic titleTxt] ++ parenSeg ++ transSeg ++ descSeg)

/-- APA 7th §9.29: omit publisher when identical to sole organisation author; omit publisher place. -/
def effectivePublisher (r : APARecord) : Option CleanText :=
  let soleOrg : Option Organisation := match r.creators with
    | [.organisation o] => some o
    | _ => none
  let rawPub : Option CleanText := match r.publisher with
    | some p => some p
    | none => match soleOrg with
      | some o => o.parentName
      | none => none
  match rawPub, soleOrg with
  | some pub, some o =>
    if foldSortChars pub.chars == foldSortChars o.name.chars then none
    else some pub
  | pub, _ => pub

def format (r : APARecord) (suffix : Option Char) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.fullDateRef r.date suffix, ct ")."]
  let authors := formatRefAuthors r.creators
  let titleSegs := titleAndMetaSegs r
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
  let pubPart : List APASegment := match effectivePublisher r with
    | some pub => [.plain (CleanText.append (ct " ") (appendPeriodSafe pub))]
    | none => []
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle
  head ++ pubPart ++ avail ++ orig

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required book title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Books
