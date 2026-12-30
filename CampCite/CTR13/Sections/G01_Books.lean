import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G01

private def bookTitleSegs (r : CTRRecord) : List RefSegment :=
  let titleTxt := r.title.renderSentenceCase
  if titleTxt.isEmpty then [] else [.italic titleTxt]

private def titleTerminalDot (r : CTRRecord) : List RefSegment :=
  if r.creators.isEmpty || r.title.isEmpty then []
  else if endsWithTerminalPunct r.title.renderSentenceCase.chars then []
  else [.plain (ct ".")]

private def creatorYearHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let titleSeg := bookTitleSegs r
  if r.creators.isEmpty then
    if titleSeg.isEmpty then [.plain yr]
    else titleSeg ++ [.plain (CleanText.append (ct " ") yr)]
  else if titleSeg.isEmpty then
    formatRefCreators listAll r.creators ++ [.plain (CleanText.append (ct " ") yr)]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " "])] ++
    titleSeg

private def editionWithVols (ed : Option CleanText) (vol : Option CleanText) : List RefSegment :=
  match ed, vol with
  | none, none => []
  | some e, none => optPlainClause (some e)
  | none, some v =>
    if v.isEmpty then []
    else [.plain (CleanText.concat [ct " (", v, ct ")."])]
  | some e, some v =>
    if e.isEmpty then
      if v.isEmpty then [] else [.plain (CleanText.concat [ct " (", v, ct ")."])]
    else if v.isEmpty then optPlainClause (some e)
    else [.plain (CleanText.concat [ct " ", e, ct " (", v, ct ")."])]

private def bookTailWithAvail (r : CTRRecord) : List RefSegment :=
  optPlainClause r.edition ++
  publisherClause r.publisher r.series ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatStandardBook (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := creatorYearHead listAll r suffix
  let tagSeg : List RefSegment := match r.formatTag with
    | none => []
    | some tag => if tag.isEmpty then [] else [.plain (CleanText.concat [ct " [", tag, ct "]"])]
  if r.creators.isEmpty then
    head ++ tagSeg ++ bookTailWithAvail r
  else if tagSeg.isEmpty then
    head ++ titleTerminalDot r ++ bookTailWithAvail r
  else
    head ++ tagSeg ++ [.plain (ct ".")] ++ bookTailWithAvail r

private def formatChapterOrEntry (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (commaAfterEds : Bool) : List RefSegment :=
  let yr := yearParen r.date suffix
  let chTitle := r.title.renderSentenceCase
  let contOpt := nonEmptyContainer r.containerTitle
  let containerSeg : List RefSegment := match contOpt with
    | none => []
    | some c => [.italic c.render]
  let locOpt := r.locator.map Locator.renderInRef
  let pubAndLoc : List RefSegment := match nonEmpty r.publisher, locOpt with
    | some p, some l => [.plain (CleanText.concat [ct " ", p, ct ", ", l, periodOrEmpty l])]
    | some p, none => optPlainClause (some p)
    | none, some l => [.plain (CleanText.concat [ct " ", l, periodOrEmpty l])]
    | none, none => []
  if r.creators.isEmpty then
    let headTail : List RefSegment := match contOpt with
      | some c => [.plain (ct " "), .italic c.render, .plain (periodOrEmpty c.render)]
      | none => [.plain (ct ".")]
    [.plain (CleanText.concat [ct "'", chTitle, ct "' ", yr])] ++
    headTail ++
    optPlainClause r.edition ++
    pubAndLoc ++
    availabilitySegments r.doi r.url r.accessedDate false
  else
    let inAndCont : List RefSegment := match formatInBookEditors r.editors, contOpt with
      | some eds, some c =>
        let sep := if commaAfterEds then ct ", " else ct " "
        [.plain (CleanText.concat [ct ", in ", eds, sep]), .italic c.render]
      | none, some c =>
        [.plain (ct ", in "), .italic c.render]
      | some eds, none =>
        [.plain (CleanText.concat [ct ", in ", eds])]
      | none, none => []
    let contDot : CleanText := match contOpt with
      | some c => periodOrEmpty c.render
      | none => ct "."
    let edSeg : List RefSegment := match nonEmpty r.edition with
      | none => [.plain contDot]
      | some e =>
        if listHasPrefix e.chars ['('] then
          [.plain (CleanText.concat [ct " ", e, periodOrEmpty e])]
        else if containerSeg.isEmpty && r.editors.isEmpty then
          [.plain (CleanText.concat [ct ". ", e, periodOrEmpty e])]
        else
          [.plain (CleanText.concat [contDot, ct " ", e, periodOrEmpty e])]
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", chTitle, ct "'"])] ++
    inAndCont ++ edSeg ++
    pubAndLoc ++
    availabilitySegments r.doi r.url r.accessedDate false

private def formatMultiVolume (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := creatorYearHead listAll r suffix
  -- CTR 13th G1.5: `(N vols).` follows title directly without an intervening period when no edition is given.
  let needsDotBeforeTail :=
    !r.creators.isEmpty && ((nonEmpty r.edition).isSome || (nonEmpty r.volume).isNone)
  let titleDot : List RefSegment := if needsDotBeforeTail then titleTerminalDot r else []
  head ++ titleDot ++ editionWithVols r.edition r.volume ++
  publisherClause r.publisher r.series ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatAudiobook (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := creatorYearHead listAll r suffix
  let narrLead :=
    if r.creators.isEmpty then ct " Narrated by "
    else CleanText.append (periodOrEmpty r.title.renderSentenceCase) (ct " Narrated by ")
  let narrSeg : List RefSegment := match nonEmpty r.narrator, nonEmpty r.formatTag with
    | some n, _ =>
      [.plain (CleanText.concat [narrLead, n, ct " [Audiobook]."])]
    | none, some tag =>
      [.plain (CleanText.concat [ct " [", tag, ct "]."])]
    | none, none => titleTerminalDot r
  let collSeg : List RefSegment := match r.collectionName, r.url, r.doi with
    | some c, none, none =>
      if c.isEmpty then []
      else
        let accSeg := match r.accessedDate with
          | some acc => [.accessed acc]
          | none => []
        [.plain (CleanText.append (ct " Available at: ") c)] ++ accSeg
    | _, _, _ => availabilitySegments r.doi r.url r.accessedDate false
  head ++ narrSeg ++ publisherClause r.publisher none ++ collSeg

private def formatHistoricalOnline (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := creatorYearHead listAll r suffix
  let printStmt := optPlainClause r.venue
  let collSeg : List RefSegment := match r.collectionName with
    | some c =>
      if c.isEmpty then availabilitySegments r.doi r.url r.accessedDate false
      else
        let accSeg := match r.accessedDate with
          | some acc => [.accessed acc]
          | none => []
        [.plain (ct " Available at: "), .italic c] ++ accSeg
    | none => availabilitySegments r.doi r.url r.accessedDate false
  head ++ titleTerminalDot r ++ optPlainClause r.edition ++ printStmt ++
  publisherClause r.publisher none ++ collSeg

private def formatSacredText (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  -- CTR 13th G1.12: sacred text titles are NOT italicized.
  let yr := yearParen r.date suffix
  let titleTxt := r.title.renderSentenceCase
  let head : List RefSegment :=
    if r.creators.isEmpty then
      if titleTxt.isEmpty then [.plain yr]
      else [.plain (CleanText.concat [titleTxt, ct " ", yr])]
    else if titleTxt.isEmpty then
      formatRefCreators listAll r.creators ++ [.plain (CleanText.append (ct " ") yr)]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " ", titleTxt, periodOrEmpty titleTxt])]
  let transParen : List RefSegment := match nonEmpty r.translator with
    | none => []
    | some t =>
      let dot := if endsWithTerminalPunct t.chars then ct ")" else ct ".)"
      [.plain (CleanText.concat [ct " (Translated by ", t, dot])]
  head ++ transParen ++ optPlainClause r.edition ++ publisherClause r.publisher r.series ++
  availabilitySegments r.doi r.url r.accessedDate false

private def formatVenueWork (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : String) (hTag : isCleanChars defaultTag.toList = true := by decide) : List RefSegment :=
  let tag := match nonEmpty r.formatTag with
    | some t => t
    | none => ct defaultTag hTag
  let head := creatorYearHead listAll r suffix
  -- CTR 13th G1.15/G1.16: venue and event dates precede `[Exhibition catalogue].` / `[Event programme].`.
  let leadSep :=
    if r.creators.isEmpty then ct " "
    else CleanText.append (periodOrEmpty r.title.renderSentenceCase) (ct " ")
  let venueAndTag : List RefSegment := match nonEmpty r.venue, nonEmpty r.eventDate with
    | some v, some d =>
      [.plain (CleanText.concat [leadSep, v, ct ", ", d, ct " [", tag, ct "]."])]
    | some v, none =>
      [.plain (CleanText.concat [leadSep, v, ct " [", tag, ct "]."])]
    | none, some d =>
      [.plain (CleanText.concat [leadSep, d, ct " [", tag, ct "]."])]
    | none, none =>
      [.plain (CleanText.concat [ct " [", tag, ct "]."])]
  head ++ venueAndTag ++ publisherClause r.publisher none ++
  availabilitySegments r.doi r.url r.accessedDate false

def format (listAll : Bool) (sub : G01Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g1_1 => formatStandardBook listAll r suffix
  | .g1_2 =>
    let head := creatorYearHead listAll r suffix
    head ++ titleTerminalDot r ++ optPlainClause r.reprintNote ++
    publisherClause r.publisher r.series ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g1_3 => formatStandardBook listAll r suffix
  | .g1_4 => formatAudiobook listAll r suffix
  | .g1_5 => formatMultiVolume listAll r suffix
  | .g1_6 => formatChapterOrEntry listAll r suffix true
  | .g1_7a => formatStandardBook listAll r suffix
  | .g1_7b => formatChapterOrEntry listAll r suffix false
  | .g1_7c => formatStandardBook listAll r suffix
  | .g1_8 => formatStandardBook listAll r suffix
  | .g1_9 =>
    let head := creatorYearHead listAll r suffix
    head ++ titleTerminalDot r ++ translatorClause r.originalLanguage r.translator ++
    optPlainClause r.edition ++ publisherClause r.publisher r.series ++
    availabilitySegments r.doi r.url r.accessedDate false
  | .g1_10 =>
    -- CTR 13th G1.10: ancient texts place translation details in parentheses directly after title.
    let head := creatorYearHead listAll r suffix
    let transInParen : List RefSegment := match nonEmpty r.translator with
      | none => titleTerminalDot r
      | some t =>
        let lead := match nonEmpty r.originalLanguage with
          | some l => CleanText.concat [ct " (Translated from the ", l, ct " by "]
          | none => ct " (Translated by "
        let dot := if endsWithTerminalPunct t.chars then ct ")" else ct ".)"
        [.plain (CleanText.concat [lead, t, dot])]
    head ++ transInParen ++ editedByClause r.editors ++
    publisherClause r.publisher r.series ++ availabilitySegments r.doi r.url r.accessedDate false
  | .g1_11 => formatHistoricalOnline listAll r suffix
  | .g1_12 => formatSacredText listAll r suffix
  | .g1_13 =>
    let head := creatorYearHead listAll r suffix
    let volTail : List RefSegment := match nonEmpty r.volume with
      | some v => [.plain (CleanText.concat [ct " (", v, ct ")."])]
      | none => titleTerminalDot r
    head ++ volTail ++ optSentence "Illustrated by " (by decide) r.illustrator ++
    translatorClause r.originalLanguage r.translator ++
    publisherClause r.publisher r.series ++ availabilitySegments r.doi r.url r.accessedDate false
  | .g1_14a | .g1_14b =>
    let head := creatorYearHead listAll r suffix
    head ++ titleTerminalDot r ++ editedByClause r.editors ++ optPlainClause r.edition ++
    publisherClause r.publisher r.series ++ availabilitySegments r.doi r.url r.accessedDate false
  | .g1_15 => formatVenueWork listAll r suffix "Exhibition catalogue" (by decide)
  | .g1_16 => formatVenueWork listAll r suffix "Event programme" (by decide)

def diagnose (sub : G01Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [{ code := ct "MISSING_TITLE", severity := .error, recordId := some r.id,
         message := ct "Required work title is missing." }]
    else []
  let missContainer :=
    match sub with
    | .g1_6 | .g1_7b =>
      if isMissingContainer r.containerTitle then
        [{ code := ct "MISSING_CONTAINER_TITLE", severity := .error, recordId := some r.id,
           message := ct "Required host book title is missing for chapter/anthology entry." }]
      else []
    | _ => []
  let missTranslator :=
    match sub with
    | .g1_9 =>
      if isMissingText r.translator then
        [{ code := ct "MISSING_TRANSLATOR", severity := .warning, recordId := some r.id,
           message := ct "Translated book (G1.9) should specify a translator." }]
      else []
    | _ => []
  missTitle ++ missContainer ++ missTranslator

end G01

end CampCite.CTR13.Sections
