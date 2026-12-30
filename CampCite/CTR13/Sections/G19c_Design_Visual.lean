import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G19c

def requireAccessedForDoi : G19Sub → Bool
  | .g19_13a | .g19_13b | .g19_14 | .g19_15 | .g19_16 | .g19_16a
  | .g19_17 | .g19_18 | .g19_19 | .g19_22 | .g19_23 | .g19_24 | .g19_25 => true
  | _ => false

private def pickTag (primary secondary : Option CleanText) (fallback : CleanText) : CleanText :=
  match firstNonEmptyOpt primary secondary with
  | some t => t
  | none => fallback

private def taggedItalicHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : CleanText) (mediumFirst : Bool := false) : List RefSegment :=
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag :=
    if mediumFirst then pickTag r.medium r.formatTag defaultTag
    else pickTag r.formatTag r.medium defaultTag
  head ++ bracketTag (some tag) ++ [.plain (ct ".")]

private def viewedSeg (acc : Option PartialDate) : List RefSegment :=
  match acc with
  | some d => [.plain (CleanText.concat [ct " (Viewed: ", d.formatAccessed, ct ")."])]
  | none => []

-- CTR 13th G19.13a/G19.13b/G19.18: location or person is followed directly by `(Viewed: date).` without a period.
private def viewedLocationSegs (loc : Option CleanText) (acc : Option PartialDate) :
    List RefSegment :=
  match nonEmpty loc, acc with
  | some v, some d =>
    [.plain (CleanText.concat [ct " ", v, ct " (Viewed: ", d.formatAccessed, ct ")."])]
  | some v, none => optPlainClause (some v)
  | none, some d => viewedSeg (some d)
  | none, none => []

private def prefixedClause (pfx foldedPfx : String)
    (hp : isCleanChars pfx.toList = true := by decide)
    (v : Option CleanText) : List RefSegment :=
  match nonEmpty v with
  | none => []
  | some t =>
    if listHasPrefix (foldSortChars t.chars) foldedPfx.toList then
      optPlainClause (some t)
    else
      optSentence pfx hp (some t)

private def ensureOnPrefix (t : CleanText) : CleanText :=
  if listHasPrefix (foldSortChars t.chars) "on ".toList then t
  else CleanText.append (ct "On ") t

private def isTruncWordBreak (c : Char) : Bool :=
  isUnicodeWhitespace c || c == '—'

private def isTrailingTruncPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ':' || c == ';' || c == '.' || c == '—'

private def takeWordsAux (limit words : Nat) (inWord : Bool) (revAcc : List Char) :
    List Char → List Char × Bool
  | [] => (revAcc.reverse, false)
  | c :: rest =>
    if isTruncWordBreak c then
      if inWord && words == limit then
        if rest.any (fun ch => !isTruncWordBreak ch) then
          (revAcc.reverse, true)
        else
          (revAcc.reverse, false)
      else
        takeWordsAux limit words false (c :: revAcc) rest
    else
      let words' := if inWord then words else words + 1
      takeWordsAux limit words' true (c :: revAcc) rest

private theorem takeWordsAux_clean (limit words : Nat) (inWord : Bool)
    (revAcc cs : List Char)
    (hAcc : isCleanChars revAcc = true) (hCs : isCleanChars cs = true) :
    isCleanChars (takeWordsAux limit words inWord revAcc cs).1 = true := by
  induction cs generalizing words inWord revAcc with
  | nil =>
    simp only [takeWordsAux, isCleanChars, List.all_reverse]
    exact hAcc
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hCs
    have hStep : isCleanChars (c :: revAcc) = true := by
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true]
      exact ⟨hCs.1, hAcc⟩
    simp only [takeWordsAux]
    split
    . split
      . split <;> (simp only [isCleanChars, List.all_reverse]; exact hAcc)
      . exact ih words false (c :: revAcc) hStep hCs.2
    . exact ih (if inWord then words else words + 1) true (c :: revAcc) hStep hCs.2

-- CTR 13th G19.13b: include up to twenty words of an inscription, followed by `…` if longer.
private def truncateWordsClean (limit : Nat) (t : CleanText) : CleanText :=
  let res := takeWordsAux limit 0 false [] t.chars
  if res.2 then
    let raw : CleanText := ⟨res.1, takeWordsAux_clean limit 0 false [] t.chars rfl t.clean⟩
    let pref := Core.FormatNormalize.stripTrailingWhere isTrailingTruncPunct raw
    CleanText.append pref (ct "…")
  else t

private def formatMonumentInscription (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := r.title.renderSentenceCase
  let yr := yearParen r.date suffix
  let head : List RefSegment :=
    if r.creators.isEmpty then
      [.plain (CleanText.concat [quotedTitle title, ct " ", yr])]
    else
      formatRefCreators listAll r.creators ++
      [.plain (CleanText.concat [ct " ", yr, ct " ", quotedTitle title])]
  let tag := pickTag r.formatTag r.medium (ct "Monument inscription")
  let tail :=
    if r.doi.isSome || r.url.isSome then
      optPlainClause r.venue ++ availabilitySegments r.doi r.url r.accessedDate true
    else
      viewedLocationSegs r.venue r.accessedDate
  head ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ tail

private def formatStructureInscription (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let title := truncateWordsClean 20 r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let extraInsc : List RefSegment :=
    if r.creators.isEmpty then
      match nonEmpty r.description with
      | some d => [.plain (ct " "), .italic (truncateWordsClean 20 d)]
      | none => []
    else []
  let tag := pickTag r.formatTag r.medium (ct "Inscription")
  let tail :=
    if r.doi.isSome || r.url.isSome then
      optPlainClause r.venue ++ availabilitySegments r.doi r.url r.accessedDate true
    else
      viewedLocationSegs r.venue r.accessedDate
  head ++ extraInsc ++ bracketTag (some tag) ++ [.plain (ct ".")] ++ tail

private def formatBodyArt (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  if r.doi.isSome || r.url.isSome then
    taggedItalicHead listAll r suffix (ct "Body art") (mediumFirst := true) ++
    availabilitySegments r.doi r.url r.accessedDate true
  else
    match nonEmptyContainer r.containerTitle with
    | some c =>
      let title := r.title.renderSentenceCase
      articleHead listAll r suffix title ++
      [.italic c.render, .plain (periodOrEmpty c.render)] ++
      optPlainClause r.publisher
    | none =>
      match firstNonEmptyOpt r.recipient r.venue with
      | some person =>
        taggedItalicHead listAll r suffix (ct "Tattoo") (mediumFirst := true) ++
        viewedLocationSegs (some (ensureOnPrefix person)) r.accessedDate
      | none =>
        if r.accessedDate.isSome then
          taggedItalicHead listAll r suffix (ct "Tattoo") (mediumFirst := true) ++
          viewedSeg r.accessedDate
        else if (firstNonEmptyOpt r.medium r.formatTag).isNone then
          G01.format listAll .g1_1 r suffix
        else
          taggedItalicHead listAll r suffix (ct "Body art") (mediumFirst := true) ++
          optPlainClause r.publisher

private def formatPattern (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  -- CTR 13th G19.25: roman pattern/design number in parentheses follows italic title before `[Medium].`.
  let title := r.title.renderSentenceCase
  let head := italicWorkHead listAll r suffix title
  let tag := pickTag r.medium r.formatTag (ct "Pattern")
  head ++ parenClause (nonEmpty r.identifier) ++
  bracketTag (some tag) ++ [.plain (ct ".")] ++
  optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G19Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g19_13a => formatMonumentInscription listAll r suffix
  | .g19_13b => formatStructureInscription listAll r suffix
  | .g19_14 =>
    -- CTR 13th G19.14: graffiti location terminates with a period before `(Viewed: date).`.
    let tail :=
      if r.doi.isSome || r.url.isSome then
        optPlainClause r.venue ++ availabilitySegments r.doi r.url r.accessedDate true
      else
        optPlainClause r.venue ++ viewedSeg r.accessedDate
    taggedItalicHead listAll r suffix (ct "Graffiti") ++ tail
  | .g19_15 =>
    taggedItalicHead listAll r suffix (ct "Silhouette") ++
    optPlainClause r.venue ++ optPlainClause r.identifier ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_16 =>
    taggedItalicHead listAll r suffix (ct "Collage") ++
    prefixedClause "Exhibited at " "exhibited at " (by decide) r.venue ++
    optPlainClause r.eventDate ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_16a =>
    taggedItalicHead listAll r suffix (ct "Digital collage") ++
    optPlainClause r.venue ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_17 =>
    taggedItalicHead listAll r suffix (ct "Cinemagraph") ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_18 => formatBodyArt listAll r suffix
  | .g19_19 =>
    taggedItalicHead listAll r suffix (ct "Packaging") (mediumFirst := true) ++
    optPlainClause r.venue ++ optPlainClause r.publisher
  | .g19_22 =>
    taggedItalicHead listAll r suffix (ct "Mood board") ++
    prefixedClause "Presented at " "presented at " (by decide) r.venue ++
    optPlainClause r.eventDate ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_23 =>
    taggedItalicHead listAll r suffix (ct "Postcard") ++
    optPlainClause r.publisher ++ optPlainClause r.venue ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_24 =>
    taggedItalicHead listAll r suffix (ct "Logo") ++
    availabilitySegments r.doi r.url r.accessedDate true
  | .g19_25 => formatPattern listAll r suffix
  | _ => []

def diagnose (sub : G19Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g19_13a | .g19_13b | .g19_14 | .g19_15 | .g19_16 | .g19_16a
  | .g19_17 | .g19_18 | .g19_19 | .g19_22 | .g19_23 | .g19_24 | .g19_25 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required visual or design work title is missing." r.id]
      else []
    let missExtra := match sub with
      | .g19_13a | .g19_13b | .g19_14 =>
        if isMissingText r.venue && r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_VENUE"
            "Inscription or graffiti should specify a location/venue." r.id .warning]
        else []
      | .g19_15 | .g19_16 | .g19_22 =>
        if isMissingText r.venue && r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_VENUE"
            "Visual work should specify a location/venue or online URL." r.id .warning]
        else []
      | .g19_16a | .g19_17 =>
        if r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_ONLINE_LOCATION"
            "Digital collage or cinemagraph should provide a DOI or URL." r.id .warning]
        else []
      | .g19_23 | .g19_25 =>
        if isMissingText r.publisher && isMissingText r.venue && r.doi.isNone && r.url.isNone then
          [missingDiag "MISSING_PUBLISHER"
            "Postcard or pattern should specify a publisher or online URL." r.id .warning]
        else []
      | _ => []
    missTitle ++ missExtra
  | _ => []

end G19c

end CampCite.CTR13.Sections
