import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Audiovisual

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def italicTitleCommaYear (r : HarvardAURecord) (yearDisp : CleanText) : List UNSWSegment :=
  let title := renderTitleVerbatim r
  if !title.isEmpty then
    let base := [.italic title]
    let withTrans := match translatedTitleOpt r with
      | some tt => appendSpaceSegs base [.plain tt]
      | none => base
    withTrans ++ [.plain (CleanText.append (ct ", ") yearDisp)]
  else [.plain yearDisp]

def formatFilm (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let s0 := italicTitleCommaYear r yearDisp
  let desc : CleanText :=
    let g := cleanGenre r.genre (ct "motion picture")
    if g.chars.map Title.asciiToLower == "film".toList then ct "film" else g
  let s1 := addCommaPlain s0 (some desc)
  let pub := r.publisher.orElse (fun _ => r.containerTitle.map ContainerTitle.text)
  let s2 := appendPublisherPlace s1 pub r.publisherPlace
  finishEntry s2 r

def formatTvProgram (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let title := renderTitleVerbatim r
  let s1 := appendTitleAndYear [] r title yearDisp false true false
  let s2 := addCommaPlain s1 (some (cleanGenre r.genre (ct "television program")))
  let s3 := appendPublisherPlace s2 r.publisher r.publisherPlace
  let s4 := addCommaPlain s3 (formatDayMonthFromDateStatus r.date)
  finishEntry s4 r

def formatTvEpisode (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let title := renderTitleVerbatim r
  let seriesOpt := r.containerTitle.bind fun c =>
    let st := renderContainerTitleMaximal r.containerPreserveCase c
    if st.isEmpty then none else some st
  let headSegs : List UNSWSegment :=
    match !title.isEmpty, seriesOpt with
    | true, some ser =>
      let base : List UNSWSegment := [.italic title]
      let withTrans := match translatedTitleOpt r with
        | some tt => appendSpaceSegs base [.plain tt]
        | none => base
      withTrans ++ [.plain (CleanText.concat [ct ": ", ser, ct " ", yearDisp])]
    | true, none => appendTitleAndYear [] r title yearDisp false true false
    | false, some ser => [.plain (CleanText.concat [ser, ct " ", yearDisp])]
    | false, none => [.plain yearDisp]
  let s3 := addCommaPlain headSegs (some (cleanGenre r.genre (ct "television program")))
  let s4 := appendPublisherPlace s3 r.publisher r.publisherPlace
  let s5 := addCommaPlain s4 (formatDayMonthFromDateStatus r.date)
  finishEntry s5 r

def formatOnlineVideo (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let s1 :=
    if hasCreators then
      let title := renderTitleVerbatim r
      let withTitle := appendTitleAndYear head r title yearDisp true true false
      addCommaPlain withTitle (r.publisherPlace.map stripStrayTrailingPeriod)
    else
      italicTitleCommaYear r yearDisp
  let s2 := addCommaPlain s1 (some (cleanGenre r.genre (ct "online video")))
  let s3 := addCommaPlain s2 (formatDayMonthFromDateStatus r.date)
  let pub := (r.containerTitle.map ContainerTitle.text).orElse (fun _ => r.publisher)
  let s4 :=
    if hasCreators then addCommaPlain s3 (pub.map stripStrayTrailingPeriod)
    else appendPublisherPlace s3 pub r.publisherPlace
  finishEntry s4 r

def formatPodcast (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleVerbatim r
  let s1 := appendTitleAndYear head r title yearDisp hasCreators true false
  let s2 := addCommaPlain s1 (some (cleanGenre r.genre (ct "podcast radio programme")))
  let pub := r.publisher.orElse (fun _ => r.containerTitle.map ContainerTitle.text)
  let s3 := appendPublisherPlace s2 pub r.publisherPlace
  let s4 := addCommaPlain s3 (formatDayMonthFromDateStatus r.date)
  finishEntry s4 r

def diagnoseAudiovisual (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required audiovisual work title is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_Audiovisual
