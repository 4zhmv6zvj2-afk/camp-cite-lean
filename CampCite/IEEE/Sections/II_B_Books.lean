import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_B_Books

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

private def appendSeriesParen (segs : List IEEESegment) (seriesOpt : Option CleanText) :
    List IEEESegment :=
  match seriesOpt with
  | none => segs
  | some s =>
    let s' := stripStrayTrailingPeriod s
    if s'.isEmpty then segs
    else appendSpaceSegs segs [.plain (concatCleanLinear [ct "(", s', ct ")"])]

private def appendBookLocators (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let s1 := match r.chapterNumber.bind cleanChapterNum? with
    | some c => addCommaPlain segs (some (CleanText.append (ct "ch. ") c))
    | none => segs
  let s2 := match r.sectionNumber.bind cleanSectionNum? with
    | some s => addCommaPlain s1 (some (CleanText.append (ct "sect. ") s))
    | none => s1
  addCommaPlain s2 (formatOptIEEELocator r.locator)

private def appendDatePart (segs : List IEEESegment) (r : IEEERecord) : List IEEESegment :=
  let (dateTxt, isNoDate) := formatDateStatusIEEE r.date r.pubStatus
  if isNoDate then appendPeriodSegs segs [.plain dateTxt]
  else addCommaPlain segs (some dateTxt)

def formatBook (r : IEEERecord) : List IEEESegment :=
  let authTxt := joinContributorsIEEE r.hasEtAl r.creators
  let titleTxt := renderTitleCaseIEEE r.titlePreserveCase r.title
  let head : List IEEESegment :=
    if !authTxt.isEmpty then
      if titleTxt.isEmpty then [.plain authTxt]
      else [.plain (CleanText.append authTxt (ct ", ")), .italic titleTxt]
    else
      match formatEditorsWithLabel r.editors with
      | some edTxt =>
        if titleTxt.isEmpty then [.plain edTxt]
        else [.plain (CleanText.append edTxt (ct " ")), .italic titleTxt]
      | none =>
        if titleTxt.isEmpty then [] else [.italic titleTxt]
  let s1 := appendSeriesParen head r.series
  let s2 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s1 (some (CleanText.append (ct "vol. ") v))
    | none => s1
  let trNames := (r.translators.map contributorIEEE).filter (fun n => !n.isEmpty)
  let edNames := (r.editors.map contributorIEEE).filter (fun n => !n.isEmpty)
  let sameTransEd := !authTxt.isEmpty && !trNames.isEmpty && trNames == edNames
  let trOpt := match formatTranslatorsIEEE r.translators with
    | some tr =>
      if sameTransEd then
        let lbl := if edNames.length == 1 then ct ", Ed." else ct ", Eds."
        some (CleanText.append tr lbl)
      else some tr
    | none => none
  let postEdOpt :=
    if !authTxt.isEmpty && !sameTransEd then formatEditorsWithLabel r.editors
    else none
  let s3a := addCommaPlain s2 trOpt
  let s3 := addCommaPlain s3a postEdOpt
  let edVerOpt := r.edition.bind formatEditionIEEE?
  let s4 := addCommaPlain s3 edVerOpt
  let langForPub := if r.translators.isEmpty then r.originalLanguage else none
  let commaBeforePub := (sameTransEd || postEdOpt.isSome) && edVerOpt.isNone
  let s5 := match formatPlacePublisher r.publisherPlace r.publisher langForPub with
    | some pp =>
      if commaBeforePub then appendCommaSegs s4 [.plain pp]
      else appendPeriodSegs s4 [.plain pp]
    | none => s4
  let s6 := appendDatePart s5 r
  let s7 := appendBookLocators s6 r
  SecIII_Online.appendOnlineTail s7 r

def formatBookChapter (r : IEEERecord) : List IEEESegment :=
  let s0 := authorQuotedTitleSegs r
  let bookTxt := r.containerTitle.map (fun c => stripStrayTrailingPeriod c.text)
    |>.bind (fun t => if t.isEmpty then none else some t)
  let s1 := match bookTxt with
    | some bt => appendSpaceSegs s0 [.plain (ct "in "), .italic bt]
    | none => s0
  let s2 := appendSeriesParen s1 r.series
  let s3 := match r.volume.bind cleanVolumeNum? with
    | some v => addCommaPlain s2 (some (CleanText.append (ct "vol. ") v))
    | none => s2
  let edOpt := formatEditorsWithLabel r.editors
  let s4 := addCommaPlain s3 edOpt
  let trOpt := formatTranslatorsIEEE r.translators
  let s5 := addCommaPlain s4 trOpt
  let edVerOpt := r.edition.bind formatEditionIEEE?
  let s6 := addCommaPlain s5 edVerOpt
  let langForPub := if r.translators.isEmpty then r.originalLanguage else none
  let commaBeforePub := edOpt.isSome && trOpt.isNone && edVerOpt.isNone
  let s7 := match formatPlacePublisher r.publisherPlace r.publisher langForPub with
    | some pp =>
      if commaBeforePub then appendCommaSegs s6 [.plain pp]
      else appendPeriodSegs s6 [.plain pp]
    | none => s6
  let s8 := appendDatePart s7 r
  let s9 := appendBookLocators s8 r
  SecIII_Online.appendOnlineTail s9 r

def diagnoseBook (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Book record requires a non-empty title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.url.isNone then
      [missingDiag "MISSING_PUBLISHER" "Book record is missing a publisher." r.id .warning]
    else []
  titleDiag ++ pubDiag

def diagnoseBookChapter (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Book chapter record requires a non-empty chapter title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Book chapter record requires a non-empty book title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.url.isNone then
      [missingDiag "MISSING_PUBLISHER" "Book chapter record is missing a publisher." r.id .warning]
    else []
  titleDiag ++ contDiag ++ pubDiag

end CampCite.IEEE.Sections.II_B_Books
