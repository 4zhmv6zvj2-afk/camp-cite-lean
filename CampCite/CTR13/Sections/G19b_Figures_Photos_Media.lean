import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books
import CampCite.CTR13.Sections.G02_Periodicals

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G19b

def requireAccessedForDoi : G19Sub → Bool
  | .g19_6b | .g19_6c | .g19_8 | .g19_9 | .g19_10 | .g19_11 | .g19_12 | .g19_20 => true
  | _ => false

private def pickTag (primary : Option CleanText) (secondary : Option CleanText)
    (fallback : CleanText) : CleanText :=
  match primary with
  | some t =>
    if !t.isEmpty then t
    else match secondary with
      | some s => if s.isEmpty then fallback else s
      | none => fallback
  | none =>
    match secondary with
    | some s => if s.isEmpty then fallback else s
    | none => fallback

private def formatIllustrationSource (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match r.containerTitle with
  | some c =>
    if r.volume.isNone && r.issue.isNone then
      match dateStatusDayMonth r.date with
      | some dm =>
        let title := r.title.renderSentenceCase
        articleHead listAll r suffix title ++
        [.italic c.render] ++
        commaTail [some dm, r.locator.map Locator.renderInRef] ++
        availabilitySegments r.doi r.url r.accessedDate false
      | none => G02.format listAll .g2_1 r suffix
    else
      G02.format listAll .g2_1 r suffix
  | none => G01.format listAll .g1_1 r suffix

private def formatTaggedOnline (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : CleanText) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag defaultTag
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatNoCreatorOnline (r : CTRRecord) (suffix : Option Char) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if title.isEmpty then [.plain yr]
    else [.italic title, .plain (CleanText.append (ct " ") yr)]
  let tag := pickTag r.medium r.formatTag (ct "Image")
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatPersonalGif (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let msg :=
    if !r.title.isEmpty then r.title.renderSentenceCase
    else pickTag r.medium r.formatTag (ct "GIF")
  let toPart := match r.recipient with
    | some rec => if rec.isEmpty then ct "" else CleanText.append (ct " to ") rec
    | none => ct ""
  let dmPart := match dateStatusDayMonth r.date with
    | some dm => CleanText.append (ct ", ") dm
    | none => ct ""
  let body := CleanText.concat [msg, toPart, dmPart, ct "."]
  if r.creators.isEmpty then
    [.plain (CleanText.concat [yr, ct " ", body])]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " ", body])]

private def formatStockImage (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag (ct "Stock image")
  let tail : List RefSegment :=
    if r.doi.isSome || r.url.isSome then
      availabilitySegments r.doi r.url r.accessedDate true
    else
      match r.accessedDate with
      | some acc => [.accessed acc]
      | none => []
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ tail

private def bracketCreator (c : Contributor) : CleanText :=
  let raw := contributorRefName c
  if listHasPrefix raw.chars ['['] then raw
  else CleanText.concat [ct "[", raw, ct "]"]

-- CTR 13th G19.12: anonymised clinical scans retain `Location: Institution.` and bracket patient label.
private def formatMedicalImage (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let isClinical := r.doi.isNone && r.url.isNone &&
    (!r.creators.isEmpty || r.venue.isSome || r.publisher.isSome)
  if !isClinical then
    formatTaggedOnline listAll r suffix (ct "Image")
  else
    let title := r.title.renderSentenceCase
    let yr := yearParen r.date suffix
    let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
    let head : List RefSegment := match r.creators with
      | [] => titleSeg ++ [.plain (CleanText.append (ct " ") yr)]
      | c :: _ =>
        [.plain (CleanText.concat [bracketCreator c, ct " ", yr, ct " "])] ++ titleSeg
    let tag := pickTag r.medium r.formatTag (ct "X-ray")
    let locInst : List RefSegment := match r.venue, r.publisher with
      | some v, some p =>
        if v.isEmpty then optPlainClause (some p)
        else if p.isEmpty then optPlainClause (some v)
        else [.plain (CleanText.concat [ct " ", v, ct ": ", p, ct "."])]
      | some v, none => optPlainClause (some v)
      | none, some p => optPlainClause (some p)
      | none, none => []
    head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ locInst

private def formatCartoon (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let title := r.title.renderSentenceCase
  let tag := pickTag r.formatTag r.medium (ct "Cartoon")
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [quotedTitle title, ct " ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " ", quotedTitle title])]
  let pubSeg : List RefSegment := match r.containerTitle with
    | none => []
    | some c =>
      let txt := c.render
      if txt.isEmpty then []
      else [.plain (ct " "), .italic txt] ++ commaTail [dateStatusDayMonth r.date]
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ pubSeg ++
  availabilitySegments r.doi r.url r.accessedDate true

private def formatPoster (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.formatTag r.medium (ct "Poster")
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause r.venue ++
  optPlainClause r.eventDate ++
  optPlainClause r.description

def format (listAll : Bool) (sub : G19Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g19_5 => formatIllustrationSource listAll r suffix
  | .g19_6a =>
    let title := r.title.renderSentenceCase
    let head := italicWorkHead listAll r suffix title
    let tag := pickTag r.medium r.formatTag (ct "Photograph")
    head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ optPlainClause r.publisher
  | .g19_6b => formatTaggedOnline listAll r suffix (ct "Photograph")
  | .g19_6c => formatNoCreatorOnline r suffix
  | .g19_7 => formatPersonalGif listAll r suffix
  | .g19_8 => formatTaggedOnline listAll r suffix (ct "Infographic")
  | .g19_9 => formatTaggedOnline listAll r suffix (ct "Clip art")
  | .g19_10 => formatStockImage listAll r suffix
  | .g19_11 => formatTaggedOnline listAll r suffix (ct "Image")
  | .g19_12 => formatMedicalImage listAll r suffix
  | .g19_20 => formatCartoon listAll r suffix
  | .g19_21 => formatPoster listAll r suffix
  | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 => []
  | .g19_13a | .g19_13b | .g19_14 | .g19_15 | .g19_16 | .g19_16a
  | .g19_17 | .g19_18 | .g19_19 | .g19_22 | .g19_23 | .g19_24 | .g19_25 => []

def diagnose (sub : G19Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g19_5 | .g19_6a | .g19_6b | .g19_6c | .g19_7 | .g19_8
  | .g19_9 | .g19_10 | .g19_11 | .g19_12 | .g19_20 | .g19_21 =>
    let missTitle :=
      if r.title.isEmpty && sub != .g19_7 then
        [missingDiag "MISSING_TITLE" "Required image or source title is missing." r.id]
      else []
    let missExtra := match sub with
      | .g19_6b | .g19_6c | .g19_8 | .g19_9 | .g19_11 =>
        if r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "Online image entry should provide a DOI or URL." r.id .warning]
        else []
      | .g19_20 =>
        if r.containerTitle.isNone then
          [missingDiag "MISSING_PUBLICATION"
            "Cartoon (G19.20) should specify the host publication title." r.id .warning]
        else []
      | _ => []
    missTitle ++ missExtra
  | _ => []

end G19b

end CampCite.CTR13.Sections
