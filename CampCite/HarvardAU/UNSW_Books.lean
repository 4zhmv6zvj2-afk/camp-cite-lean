import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Books

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

/-- UNSW Harvard book reference: `Author, I Year, *Book title*, 2nd edn, vol. X, ed. ..., trans. ..., Publisher, Place.` -/
def formatBook (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := addCommaPlain s1 (r.edition.bind formatEditionUNSW?)
  let s3 := addCommaPlain s2 ((r.volume.bind cleanVolumeNum?).map (CleanText.append (ct "vol. ")))
  let s4 :=
    if !r.creators.isEmpty && !r.editors.isEmpty then
      match joinNaturalContributorsUNSW r.editors with
      | some edNames =>
        let lbl := if r.editors.length == 1 then ct " (ed.)" else ct " (eds)"
        addCommaPlain s3 (some (CleanText.append edNames lbl))
      | none => s3
    else s3
  let s5 :=
    match joinNaturalContributorsUNSW r.translators with
    | some trNames => addCommaPlain s4 (some (CleanText.append (ct "trans. ") trNames))
    | none => s4
  let s6 := appendPublisherPlace s5 r.publisher r.publisherPlace
  let s7 := match r.partLabel.map stripStrayTrailingPeriod with
    | some pl =>
      if pl.isEmpty then s6
      else appendSpaceSegs (ensureTerminalPeriod s6) [.plain pl]
    | none => s6
  let s8 := addCommaPlain s7 (cleanGenre? r.genre)
  let s9 := addCommaPlain s8 (r.version.bind formatVersionUNSW?)
  ensureTerminalPeriod (appendArchiveOrOnlineTail s9 r)

/-- UNSW Harvard book chapter: `Author, I Year, 'Chapter title', in W Hudson & G Bolton (eds), *Book title*, Publisher, Place, pp. 23-38.` -/
def formatBookChapter (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let bookTitle : CleanText := match r.containerTitle with
    | some c => renderContainerTitleMinimal r.containerPreserveCase c
    | none => CleanText.empty
  let edNamesOpt := joinNaturalContributorsUNSW r.editors
  let s2 :=
    if edNamesOpt.isSome || !bookTitle.isEmpty then
      let inSegs : List UNSWSegment :=
        match edNamesOpt with
        | some edNames =>
          let lbl := if r.editors.length == 1 then ct "ed." else ct "eds"
          let lead := CleanText.concat [ct "in ", edNames, ct " (", lbl, ct ")"]
          if bookTitle.isEmpty then [.plain lead]
          else [.plain (CleanText.append lead (ct ", ")), .italic bookTitle]
        | none =>
          [.plain (ct "in "), .italic bookTitle]
      appendCommaSegs s1 inSegs
    else s1
  let s3 := addCommaPlain s2 (r.edition.bind formatEditionUNSW?)
  let s4 := addCommaPlain s3 ((r.volume.bind cleanVolumeNum?).map (CleanText.append (ct "vol. ")))
  let s5 :=
    match joinNaturalContributorsUNSW r.translators with
    | some trNames => addCommaPlain s4 (some (CleanText.append (ct "trans. ") trNames))
    | none => s4
  let s6 := appendPublisherPlace s5 r.publisher r.publisherPlace
  let s7 := addCommaPlain s6 (formatOptLocatorUNSW r.locator)
  finishEntry s7 r

def diagnoseBook (r : HarvardAURecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required book title is missing." r.id]
    else []
  let isOnlineEbook :=
    (r.url.isSome || r.doi.isSome) && (cleanGenre? r.genre).isSome
  let dPlace :=
    if Core.FormatNormalize.isMissingText r.publisherPlace && !isOnlineEbook then
      [missingDiag "MISSING_PUBLISHER_PLACE"
        "Missing city or place of publication (expected for UNSW Harvard books)." r.id .warning]
    else []
  dTitle ++ dPlace

def diagnoseBookChapter (r : HarvardAURecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required chapter title is missing." r.id]
    else []
  let dBook :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required edited book title is missing." r.id]
    else []
  let dPlace :=
    if Core.FormatNormalize.isMissingText r.publisherPlace then
      [missingDiag "MISSING_PUBLISHER_PLACE"
        "Missing city or place of publication (expected for UNSW Harvard book chapters)." r.id .warning]
    else []
  dTitle ++ dBook ++ dPlace

end CampCite.HarvardAU.UNSW_Books
