import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Books

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

def bookParenthetical (r : APARecord) (includeEditors : Bool) : Option CleanText :=
  let edKeys := r.editors.map contributorSortKey
  let trKeys := r.translators.map contributorSortKey
  let sameEdTr := includeEditors && !r.editors.isEmpty && !r.translators.isEmpty && edKeys == trKeys
  let isIllustrator : Contributor → Bool
    | .person p => p.role == .illustrator
    | .organisation _ => false
  let illusGroup : Option CleanText :=
    let names := (r.otherContributors.filter isIllustrator).map contributorNaturalNameAPA
      |>.filter (fun n => !n.isEmpty)
    if names.isEmpty then none
    else some (CleanText.append (joinNaturalNamesAPA names) (ct ", Illus."))
  let contribParts : List CleanText :=
    if sameEdTr then
      let names := r.editors.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
      let edTrGroup : Option CleanText :=
        if names.isEmpty then none
        else
          let lbl := if names.length > 1 then ct ", Eds. & Trans." else ct ", Ed. & Trans."
          some (CleanText.append (joinNaturalNamesAPA names) lbl)
      [edTrGroup, illusGroup].filterMap id
    else
      let edGroup : Option CleanText :=
        if !includeEditors then none
        else
          let names := r.editors.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
          if names.isEmpty then none
          else
            let lbl := if names.length > 1 then ct ", Eds." else ct ", Ed."
            some (CleanText.append (joinNaturalNamesAPA names) lbl)
      let trGroup : Option CleanText :=
        let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
        if names.isEmpty then none
        else some (CleanText.append (joinNaturalNamesAPA names) (ct ", Trans."))
      [edGroup, trGroup, illusGroup].filterMap id
  let contribGroup : Option CleanText :=
    if contribParts.isEmpty then none
    else some (CleanText.intercalate (ct "; ") contribParts)
  let vtOpt := r.volumeTitle.bind fun vt =>
    substantiveText? (renderTextSentence r.volumeTitlePreserveCase vt)
  let volOpt := if vtOpt.isSome then none else r.volume.bind formatBookVolume?
  let edOpt := r.edition.bind formatEditionAPA?
  let edVolParts : List CleanText := [edOpt, volOpt].filterMap id
  let edVolGroup : Option CleanText :=
    if edVolParts.isEmpty then none
    else some (CleanText.intercalate (ct ", ") edVolParts)
  let groups := [contribGroup, edVolGroup].filterMap id
  if groups.isEmpty then none
  else some (CleanText.intercalate (ct "; ") groups)

def bookTitleSegs (r : APARecord) (includeEditors : Bool) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  if titleTxt.isEmpty then []
  else
    let vtOpt := r.volumeTitle.bind fun vt =>
      substantiveText? (renderTextSentence r.volumeTitlePreserveCase vt)
    let mainTitle : CleanText :=
      match vtOpt with
      | some vtTxt =>
        let baseTitle := collapseTerminalPunctClean titleTxt
        let volSeg := match r.volume.bind formatBookVolume? with
          | some v => CleanText.concat [v, ct ". ", vtTxt]
          | none => vtTxt
        let sep := match baseTitle.chars.getLast? with
          | some ':' | some '?' | some '!' => ct " "
          | _ => ct ": "
        let joinedBase := if sep == ct ": " then stripTrailingDotClean baseTitle else baseTitle
        CleanText.concat [joinedBase, sep, volSeg]
      | none => titleTxt
    let parenSeg : List APASegment := match bookParenthetical r includeEditors with
      | some p => [.plain (CleanText.concat [ct " (", p, ct ")"])]
      | none => []
    let transBrackets := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
    let tbSeg : List APASegment := if transBrackets.isEmpty then [] else [.plain transBrackets]
    titleWithSuffixSegs [.italic mainTitle] (parenSeg ++ tbSeg)

def formatBook (r : APARecord) (suffix : Option Char) : List APASegment :=
  let includeEditors := !r.creators.isEmpty
  let head := formatAuthorDateHead r suffix (bookTitleSegs r includeEditors)
  let pubPart := publisherSegs r r.publisher
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle true
  head ++ pubPart ++ avail ++ orig

/-- APA 7th §10.2 reference work: standalone work or dictionary/encyclopedia entry (`In ...`). -/
def formatReferenceWork (r : APARecord) (suffix : Option Char) : List APASegment :=
  if r.containerTitle.isNone then
    formatBook r suffix
  else
    let titleTxt := renderTitleSentence r.titlePreserveCase r.title
    let titleSegs : List APASegment :=
      if titleTxt.isEmpty then []
      else
        let trParen := translatorsParenSeg r
        let tb := translatedTitleText r
        let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
        titleWithSuffixSegs [.plain titleTxt] (trParen ++ tbSeg)
    let head := formatAuthorDateHead r suffix titleSegs
    let src := bookChapterSourceBlock r (stackedBracketsText r.descriptors r.genre)
    let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
    let pubPart := publisherSegs r r.publisher
    let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
    let orig := originalWorkSegments r.originalDate r.originalTitle false
    head ++ srcPart ++ pubPart ++ avail ++ orig

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required book or reference work title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Books
