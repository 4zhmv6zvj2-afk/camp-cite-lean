import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G10a

private def isWrappedParens (t : CleanText) : Bool :=
  match t.chars, t.chars.getLast? with
  | '(' :: _, some ')' => true
  | _, _ => false

private def parenIdClause (dotBefore : Bool) (r : CTRRecord) (v : Option CleanText) :
    List RefSegment :=
  let leadDot : CleanText :=
    if dotBefore then
      if r.creators.isEmpty then ct "." else periodOrEmpty r.title.renderSentenceCase
    else ct ""
  match nonEmpty v with
  | none =>
    if r.creators.isEmpty then [.plain (ct ".")]
    else [.plain (periodOrEmpty r.title.renderSentenceCase)]
  | some t =>
    let inner :=
      if isWrappedParens t then t
      else CleanText.concat [ct "(", t, ct ")"]
    [.plain (CleanText.concat [leadDot, ct " ", inner, ct "."])]

private def joinSeriesAndId (ser : Option CleanText) (id : Option CleanText) : Option CleanText :=
  match nonEmpty ser, nonEmpty id with
  | some s, some i => some (CleanText.concat [s, ct " ", i])
  | some s, none => some s
  | none, some i => some i
  | none, none => none

private def formatHansardEntry (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let sourceSeg : List RefSegment := match r.containerTitle with
    | some c => [.italic c.render]
    | none => []
  let datePart := match nonEmpty r.eventDate with
    | some d => some d
    | none => dateStatusDayMonth r.date
  let tailItems := commaParts [datePart, nonEmpty r.volume, nonEmpty r.identifier, r.locator.map Locator.renderInRef]
  let hasFollowing := !sourceSeg.isEmpty || !tailItems.isEmpty
  let head := articleHeadTerm listAll r suffix r.title.renderSentenceCase hasFollowing
  let tail :=
    if !hasFollowing then []
    else if sourceSeg.isEmpty then
      let body := CleanText.intercalate (ct ", ") tailItems
      [.plain (CleanText.append body (periodOrEmpty body))]
    else
      commaTail [datePart, nonEmpty r.volume, nonEmpty r.identifier, r.locator.map Locator.renderInRef]
  head ++ sourceSeg ++ tail ++ availabilitySegments r.doi r.url r.accessedDate false

private def formatBill (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let house := match nonEmpty r.venue with
    | some v => some v
    | none => r.containerTitle.map ContainerTitle.render
  -- CTR 13th G10.4: Bills carry no separate author slot and take a period after `(year)`.
  let head : List RefSegment :=
    if title.isEmpty then [.plain (CleanText.append yr (ct "."))]
    else [.italic title, .plain (CleanText.concat [ct " ", yr, ct "."])]
  head ++ optPlainClause house ++ optPlainClause r.identifier ++
  optPlainClause r.publisher ++ availabilitySegments r.doi r.url r.accessedDate false

private def formatActWithJurisdiction (r : CTRRecord) : List RefSegment :=
  let title := r.title.renderSentenceCase
  -- CTR 13th G10.5/G10.10: year is inside the Act title; chapter/number stays italic, jurisdiction is plain.
  let fullTitle := match nonEmpty r.identifier with
    | some id =>
      let base := FormatNormalize.stripMetaAndDotsClean title
      if base.isEmpty then id else CleanText.concat [base, ct ", ", id]
    | none => title
  let titleSeg : List RefSegment := if fullTitle.isEmpty then [] else [.italic fullTitle]
  let jurSeg : List RefSegment := match nonEmpty r.jurisdiction with
    | some j => [.plain (CleanText.concat [ct " (", j, ct ")."])]
    | none => [.plain (periodOrEmpty fullTitle)]
  titleSeg ++ jurSeg ++ availabilitySegments r.doi r.url r.accessedDate false

private def formatInstrument (r : CTRRecord) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  let idSeg : List RefSegment := match nonEmpty r.identifier with
    | some id =>
      let wrapped := if isWrappedParens id then id else CleanText.concat [ct "(", id, ct ")"]
      [.plain (CleanText.concat [ct " ", wrapped, ct "."])]
    | none => [.plain (periodOrEmpty title)]
  titleSeg ++ idSeg ++ availabilitySegments r.doi r.url r.accessedDate false

def requireAccessedForDoi (_sub : G10Sub) : Bool := false

def format (listAll : Bool) (sub : G10Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g10_1 =>
    italicWorkHead listAll r suffix r.title.renderSentenceCase ++
    parenIdClause true r r.identifier ++
    optPlainClause r.publisher ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g10_2 =>
    italicWorkHead listAll r suffix r.title.renderSentenceCase ++
    parenIdClause true r (joinSeriesAndId r.series r.identifier) ++
    optPlainClause r.publisher ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g10_3a | .g10_3b =>
    formatHansardEntry listAll r suffix
  | .g10_4 =>
    formatBill r suffix
  | .g10_5 =>
    formatActWithJurisdiction r
  | .g10_6 | .g10_7a | .g10_7b | .g10_8 | .g10_8a
  | .g10_9a | .g10_9b | .g10_9c | .g10_9d =>
    formatInstrument r
  | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 => []

def diagnose (sub : G10Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 => []
  | _ =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required legal/parliamentary title is missing." r.id]
      else []
    let missContainer :=
      match sub with
      | .g10_3a | .g10_3b =>
        if isMissingContainer r.containerTitle then
          [missingDiag "MISSING_SOURCE_TITLE"
            "Parliamentary debate or written record (G10.3) requires a source title." r.id]
        else []
      | _ => []
    let missId :=
      match sub with
      | .g10_1 | .g10_4 | .g10_6 | .g10_7a | .g10_7b | .g10_8a
      | .g10_9a | .g10_9b | .g10_9c | .g10_9d =>
        if isMissingText r.identifier then
          [missingDiag "MISSING_IDENTIFIER"
            "Paper, bill, or statutory instrument number is recommended." r.id .warning]
        else []
      | _ => []
    missTitle ++ missContainer ++ missId

end G10a

end CampCite.CTR13.Sections
