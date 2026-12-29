import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon

namespace CampCite.APA7.FormatMeta

open CampCite.Core
open CampCite.APA7.FormatCommon

def sameEntity (a b : CleanText) : Bool :=
  let na := stripTrailingCommasAndDotsClean (Title.trimCollapseClean a)
  let nb := stripTrailingCommasAndDotsClean (Title.trimCollapseClean b)
  !na.isEmpty && !nb.isEmpty && foldSortChars na.chars == foldSortChars nb.chars

def stripLeadingSpaceClean (t : CleanText) : CleanText :=
  match h : t.chars with
  | ' ' :: rest =>
    ⟨rest, by
      have hc := t.clean; rw [h] at hc
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc; exact hc.2⟩
  | _ => t

def stripHandleSigilChars (cs : List Char) : List Char :=
  match cs with
  | '@' :: rest =>
    let body := rest.dropWhile isBlankChar
    if body.isEmpty then cs else body
  | 'u' :: '/' :: rest | 'U' :: '/' :: rest
  | 'r' :: '/' :: rest | 'R' :: '/' :: rest =>
    if rest.isEmpty then cs else rest
  | _ => cs

private def bareHandlePlatforms : List (List Char) :=
  ["reddit", "quora", "stack overflow", "stackoverflow", "hacker news",
   "github", "gitlab", "forum", "discourse"].map String.toList

private def containsAsciiSublist (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | _ =>
    let rec go : List Char → Bool
      | [] => false
      | c :: cs => listHasPrefix (c :: cs) needle || go cs
    go hay

def normalizeHandleAPA? (h : CleanText) (prependAt : Bool := true) : Option CleanText :=
  let t := Title.trimCollapseClean h
  match t.chars with
  | [] => none
  | '@' :: rest =>
    let body := rest.dropWhile isBlankChar
    if body.isEmpty then none
    else CleanText.ofChars? ('@' :: body)
  | 'u' :: '/' :: rest | 'U' :: '/' :: rest
  | 'r' :: '/' :: rest | 'R' :: '/' :: rest =>
    if rest.isEmpty then none else some t
  | _ =>
    if !prependAt || t.chars.any isUnicodeWhitespace then some t
    else some (CleanText.append (ct "@") t)

def normalizeHandleForRecordAPA? (r : APARecord) (h : CleanText) : Option CleanText :=
  let platLow := match r.containerTitle with
    | some c => (Title.trimCollapseClean c.text).chars.map Title.asciiToLower
    | none => []
  let genreLow := match r.genre with
    | some g => (Title.trimCollapseClean g).chars.map Title.asciiToLower
    | none => []
  let isForum :=
    r.apaSection == .ch10_15_social &&
    (bareHandlePlatforms.contains platLow || containsAsciiSublist genreLow "forum".toList)
  normalizeHandleAPA? h (!isForum)

def stripOuterPairClean (openC closeC : Char) (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  let dropL : CleanText := match h : t1.chars with
    | c :: rest =>
      if c == openC then
        ⟨rest, by
          have hc := t1.clean; rw [h] at hc
          simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc; exact hc.2⟩
      else t1
    | _ => t1
  let dropR : CleanText := match h : dropL.chars.reverse with
    | c :: rest =>
      if c == closeC then
        ⟨rest.reverse, by
          have hc : isCleanChars dropL.chars.reverse = true := by
            rw [isCleanChars_reverse_eq]; exact dropL.clean
          rw [h] at hc
          simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc
          rw [isCleanChars_reverse_eq]; exact hc.2⟩
      else dropL
    | _ => dropL
  Title.trimCollapseClean dropR

def stripOuterBracketsClean (t : CleanText) : CleanText :=
  stripOuterPairClean '[' ']' t

def isEmptyDelimOnly (t : CleanText) : Bool :=
  (stripOuterBracketsClean (stripOuterPairClean '(' ')' (Title.trimCollapseClean t))).isEmpty

def nonEmptyField? (t : CleanText) : Option CleanText :=
  let t1 := Title.trimCollapseClean t
  if t1.isEmpty || isEmptyDelimOnly t1 then none else some t1

def cleanGenre? (g : CleanText) : Option CleanText :=
  let c := stripOuterBracketsClean g
  if c.isEmpty || isEmptyDelimOnly c then none else some c

def translatedTitleText (r : APARecord) : CleanText :=
  match r.translatedTitle with
  | some tt =>
    let clean := stripOuterBracketsClean tt
    if clean.isEmpty || isEmptyDelimOnly clean then CleanText.empty
    else CleanText.concat [ct " [", clean, ct "]"]
  | none => CleanText.empty

def stackedBracketsText (descriptors : List CleanText) (genre : Option CleanText)
    (defaultGenre : Option CleanText := none) : CleanText :=
  let effectiveGenre :=
    match genre.bind cleanGenre? with
    | some g => some g
    | none => defaultGenre.bind cleanGenre?
  let rawList := descriptors ++ (match effectiveGenre with | some g => [g] | none => [])
  let rec dedup (seen : KeySet (List Char)) : List CleanText → List CleanText
    | [] => []
    | x :: xs =>
      let cleaned := stripOuterBracketsClean x
      if cleaned.isEmpty || isEmptyDelimOnly cleaned then dedup seen xs
      else
        let key := foldSortChars cleaned.chars
        if seen.contains cmpCharList key then dedup seen xs
        else capitalizeFirstChar cleaned :: dedup (seen.insert cmpCharList key) xs
  let labels := dedup .empty rawList
  labels.foldr
    (fun lbl acc => CleanText.append (ct " [") (CleanText.append lbl (CleanText.append (ct "]") acc)))
    CleanText.empty

def stripLeadingPrefixes (prefixes : List (List Char)) (t : CleanText)
    (fallbackOriginal : Bool := true) : CleanText :=
  let cs := t.chars
  let low := cs.map Title.asciiToLower
  let trimmed := match prefixes.find? (fun p => listHasPrefix low p) with
    | none => cs.dropWhile (fun c => c == ' ')
    | some p => (cs.drop p.length).dropWhile (fun c => c == ' ')
  match CleanText.ofChars? trimmed with
  | some r => if fallbackOriginal && r.isEmpty then t else r
  | none => t

def formatBookVolume? (v : CleanText) : Option CleanText :=
  let clean := stripTrailingCommasAndDotsClean (Title.trimCollapseClean v)
  if clean.isEmpty || isEmptyDelimOnly clean then none
  else
    let low := clean.chars.map Title.asciiToLower
    let pluralPrefs := ["volumes ", "vols. ", "vols ", "volumes", "vols.", "vols"].map String.toList
    let singPrefs := ["volume ", "vol. ", "vol ", "volume", "vol.", "vol"].map String.toList
    let hasPluralPref := pluralPrefs.any (fun p => listHasPrefix low p)
    let stripped := stripLeadingPrefixes (pluralPrefs ++ singPrefs) clean false
    if stripped.isEmpty || isEmptyDelimOnly stripped then none
    else
      let body := normalizeHyphensClean stripped
      let isPlural :=
        hasPluralPref || body.chars.contains '–' || body.chars.contains ',' || body.chars.contains '&'
      if isPlural then some (CleanText.append (ct "Vols. ") body)
      else some (CleanText.append (ct "Vol. ") body)

private def parseAsciiNat? : List Char → Option Nat
  | [] => none
  | cs =>
    cs.foldlM (fun acc c =>
      if '0' <= c && c <= '9' then some (acc * 10 + (c.toNat - '0'.toNat))
      else none) 0

private def ordinalSuffixEd (n : Nat) : CleanText :=
  let rem100 := n % 100
  if rem100 == 11 || rem100 == 12 || rem100 == 13 then ct "th ed."
  else match n % 10 with
    | 1 => ct "st ed."
    | 2 => ct "nd ed."
    | 3 => ct "rd ed."
    | _ => ct "th ed."

private def normalizeUkEdnClean (t : CleanText) : CleanText :=
  let lowRev := t.chars.reverse.map Title.asciiToLower
  let dropCount :=
    match lowRev with
    | '.' :: 'n' :: 'd' :: 'e' :: [] => some 4
    | '.' :: 'n' :: 'd' :: 'e' :: ' ' :: _ => some 4
    | 'n' :: 'd' :: 'e' :: [] => some 3
    | 'n' :: 'd' :: 'e' :: ' ' :: _ => some 3
    | _ => none
  match dropCount with
  | none => t
  | some n =>
    match CleanText.ofChars? (t.chars.reverse.drop n).reverse with
    | some pre => CleanText.append pre (ct "ed.")
    | none => t

private def parseBareOrdinalNat? (cs : List Char) : Option Nat :=
  let digits := cs.takeWhile (fun c => '0' <= c && c <= '9')
  let suf := (cs.drop digits.length).map Title.asciiToLower
  match parseAsciiNat? digits with
  | some n =>
    if n > 0 && (suf == "st".toList || suf == "nd".toList || suf == "rd".toList || suf == "th".toList) then
      some n
    else none
  | none => none

def formatEditionAPA? (e : CleanText) : Option CleanText :=
  let t := stripTrailingCommasClean (Title.trimCollapseClean e)
  if t.isEmpty || isEmptyDelimOnly t then none
  else
    match parseAsciiNat? t.chars with
    | some n =>
      if n == 0 then none
      else some (CleanText.append (CleanText.ofNat n) (ordinalSuffixEd n))
    | none =>
      match parseBareOrdinalNat? t.chars with
      | some n => some (CleanText.append (CleanText.ofNat n) (ordinalSuffixEd n))
      | none => some (normalizeUkEdnClean t)

def cleanVersionBody? (v : CleanText) : Option CleanText :=
  nonEmptyField? (stripTrailingCommasAndDotsClean (Title.trimCollapseClean v))

def formatVersionAPA? (v : CleanText) : Option CleanText :=
  match cleanVersionBody? v with
  | none => none
  | some t =>
    let low := t.chars.map Title.asciiToLower
    let bareTokens := ["version", "ver.", "ver", "v.", "v"].map String.toList
    if bareTokens.contains low then none
    else if listHasPrefix low "version ".toList then
      match CleanText.ofChars? ((t.chars.drop 8).dropWhile isUnicodeWhitespace) with
      | some body =>
        if body.isEmpty || isEmptyDelimOnly body then none
        else some (CleanText.append (ct "Version ") body)
      | none => none
    else if listHasPrefix low "version".toList then
      some (capitalizeFirstChar t)
    else
      match t.chars with
      | 'v' :: '.' :: rest | 'V' :: '.' :: rest
      | 'v' :: ' ' :: rest | 'V' :: ' ' :: rest =>
        let bodyChars := rest.dropWhile isUnicodeWhitespace
        match bodyChars with
        | [] => none
        | d :: _ =>
          if '0' <= d && d <= '9' then
            (CleanText.ofChars? bodyChars).map (CleanText.append (ct "Version "))
          else some t
      | 'v' :: d :: rest =>
        if '0' <= d && d <= '9' then
          (CleanText.ofChars? (d :: rest)).map (CleanText.append (ct "Version "))
        else some t
      | 'V' :: d :: _ =>
        if '0' <= d && d <= '9' then some (CleanText.append (ct "Version ") t)
        else some t
      | d :: _ =>
        if '0' <= d && d <= '9' then some (CleanText.append (ct "Version ") t)
        else some t
      | [] => none

def formatArticleNumber? (num : CleanText) : Option CleanText :=
  let clean := stripTrailingCommasAndDotsClean (Title.trimCollapseClean num)
  if clean.isEmpty || isEmptyDelimOnly clean then none
  else
    let low := clean.chars.map Title.asciiToLower
    if low == "article".toList then none
    else if listHasPrefix low "article ".toList then
      match CleanText.ofChars? ((clean.chars.drop 8).dropWhile isUnicodeWhitespace) with
      | some body =>
        if body.isEmpty || isEmptyDelimOnly body then none
        else some (CleanText.append (ct "Article ") body)
      | none => none
    else some (CleanText.append (ct "Article ") clean)

def formatSupplementAPA? (s : CleanText) : Option CleanText :=
  let t := stripTrailingCommasAndDotsClean (Title.trimCollapseClean s)
  if t.isEmpty || isEmptyDelimOnly t then none
  else if t.chars.all (fun c => '0' <= c && c <= '9') then
    some (CleanText.append (ct "Suppl. ") t)
  else some t

def formatJournalLocator (artNum : Option CleanText) (loc : Option Locator) : Option CleanText :=
  match artNum.bind formatArticleNumber? with
  | some anum => some anum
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
        | .articleNumber num => formatArticleNumber? num
        | .roman v => some v
        | .list ps => some (CleanText.intercalate (ct ", ") (ps.map normalizeHyphensClean))
        | other => some other.renderInRef

def formatBookLocator (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l =>
    if !l.isValid then none
    else some l.renderInText

end CampCite.APA7.FormatMeta
