import CampCite.Core
import CampCite.Chicago18.Section

namespace CampCite.Chicago18.FormatText

open CampCite.Core

private theorem isCleanChars_flatMap_chars (xs : List CleanText) :
    isCleanChars (xs.flatMap CleanText.chars) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, isCleanChars_append, x.clean, ih, Bool.and_self]

def concatCleanLinear (xs : List CleanText) : CleanText :=
  ⟨xs.flatMap CleanText.chars, isCleanChars_flatMap_chars xs⟩

def intersperseClean (sep : CleanText) : List CleanText → List CleanText
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: intersperseClean sep xs

def intercalateCleanLinear (sep : CleanText) (xs : List CleanText) : CleanText :=
  concatCleanLinear (intersperseClean sep xs)

def stripTrailingCommasClean (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => c == ',' || isUnicodeWhitespace c) t

def stripTrailingDotsClean (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => c == '.' || isUnicodeWhitespace c) t

def stripStrayTrailingPeriod (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  match t1.chars.reverse with
  | '.' :: '.' :: '.' :: _ => t1
  | '.' :: '.' :: _ => stripTrailingDotsClean t1
  | '.' :: _ => stripTrailingDotClean t1
  | _ => t1

def endsWithQuestionOrBang (t : CleanText) : Bool :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '?' :: _ | '!' :: _ => true
  | _ => false

private def toEnDashChar (c : Char) : Char :=
  if c == '-' then '–' else c

private theorem map_char_clean (f : Char → Char)
    (hf : ∀ c, isForbiddenControl c = false → isForbiddenControl (f c) = false)
    (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map f) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hf c h.1, ih h.2⟩

private theorem toEnDashChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (toEnDashChar c) = false := by
  unfold toEnDashChar; split
  . rfl
  . exact h

def normalizeToEnDashes (t : CleanText) : CleanText :=
  ⟨t.chars.map toEnDashChar, map_char_clean toEnDashChar toEnDashChar_clean t.chars t.clean⟩

def quotePlain (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else concatCleanLinear [ct "\"", body, ct "\""]

def quoteWithComma (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then concatCleanLinear [ct "\"", body, ct "\""]
  else concatCleanLinear [ct "\"", body, ct ",\""]

def quoteWithPeriod (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then concatCleanLinear [ct "\"", body, ct "\""]
  else concatCleanLinear [ct "\"", body, ct ".\""]

/-- CMOS 18th §8.159: lowercase articles, coordinating conjunctions, and prepositions regardless of length. -/
private def chicagoMinorWords : List (List Char) :=
  ["a", "an", "the",
   "and", "but", "for", "nor", "or", "so", "yet",
   "about", "above", "across", "after", "against", "along", "amid", "among", "around",
   "as", "at", "before", "behind", "below", "beneath", "beside", "besides", "between",
   "beyond", "by", "concerning", "despite", "down", "during", "except", "from", "in",
   "inside", "into", "like", "near", "of", "off", "on", "onto", "out", "outside",
   "over", "past", "per", "regarding", "since", "through", "throughout", "till", "to",
   "toward", "towards", "under", "underneath", "until", "unto", "up", "upon", "versus",
   "via", "with", "within", "without"].map String.toList

private def isMinorWordChars (cs : List Char) : Bool :=
  let stripped := cs.dropWhile (fun c => !isAsciiAlnum c)
    |>.reverse.dropWhile (fun c => !isAsciiAlnum c) |>.reverse
  chicagoMinorWords.contains (stripped.map Title.asciiToLower)

private def isWordToken : TitleToken → Bool
  | .punct _ => false
  | _ => true

private def hasLaterWord : List TitleToken → Bool
  | [] => false
  | tok :: rest => isWordToken tok || hasLaterWord rest

private def isSubtitleBreakToken : TitleToken → Bool
  | .punct p => p.chars == [':'] || p.chars == ['?'] || p.chars == ['!'] || p.chars == ['—'] || p.chars == ['.']
  | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
    match w.chars.getLast? with
    | some ':' | some '?' | some '!' | some '—' => true
    | _ => false

private def capHyphenParts (forceFirst forceLast : Bool) (w : CleanText) : CleanText :=
  if !w.chars.contains '-' then
    if forceFirst || forceLast || !isMinorWordChars w.chars then Title.capitalizeClean w
    else Title.lowerClean w
  else
    let parts := splitOnCharClean '-' false w
    let n := parts.length
    let rec mapParts (idx : Nat) : List CleanText → List CleanText
      | [] => []
      | p :: ps =>
        let isFirstPart := idx == 0
        let isLastPart := idx + 1 == n
        let p' :=
          if (isFirstPart && forceFirst) || (isLastPart && forceLast) || isFirstPart ||
             !isMinorWordChars p.chars then
            Title.capitalizeClean p
          else
            Title.lowerClean p
        p' :: mapParts (idx + 1) ps
    intercalateCleanLinear (ct "-") (mapParts 0 parts)

private def applyHeadlineTokens (toks : List TitleToken) : List TitleToken :=
  let rec go (capNext : Bool) : List TitleToken → List TitleToken
    | [] => []
    | tok :: rest =>
      let isLastWord := isWordToken tok && !hasLaterWord rest
      let tok' := match tok with
        | .plainWord w => .properNoun (capHyphenParts capNext isLastWord w)
        | other => other
      let nextCap :=
        if isSubtitleBreakToken tok then true
        else match tok with
          | .punct _ => capNext
          | _ => false
      tok' :: go nextCap rest
  go true toks

private def preservePlainWord : TitleToken → TitleToken
  | .plainWord w => .properNoun w
  | tok => tok

def renderTitleCaseChicago (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  let normToks := wt.tokens.filterMap Title.normalizeToken
  let wt' : WorkTitle :=
    if preserveCase then { tokens := normToks.map preservePlainWord }
    else { tokens := applyHeadlineTokens normToks }
  stripStrayTrailingPeriod wt'.renderTitleCase

private def lowercaseVersusToken : TitleToken → TitleToken
  | .plainWord w =>
    let low := w.chars.map Title.asciiToLower
    if low == "v".toList || low == "v.".toList || low == "vs.".toList then
      .properNoun (Title.lowerClean w)
    else .plainWord w
  | tok => tok

def renderCaseTitleChicago (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  renderTitleCaseChicago preserveCase { tokens := wt.tokens.map lowercaseVersusToken }

private def dropCommonPrefix : List Char → List Char → List Char
  | a :: as, b :: bs => if a == b then dropCommonPrefix as bs else b :: bs
  | _, bs => bs

/-- CMOS 18th §9.61 inclusive number elision (`3–10`, `100–104`, `101–8`, `321–28`, `1496–500`). -/
def formatInclusiveRangeChicago (start finish : Nat) : CleanText :=
  if finish <= start then CleanText.ofNat start
  else
    let sText := CleanText.ofNat start
    let fText := CleanText.ofNat finish
    let suffixText :=
      if start < 100 || start % 100 == 0 || sText.chars.length != fText.chars.length then
        fText
      else
        let changed := dropCommonPrefix sText.chars fText.chars
        let keepChars :=
          if start % 100 < 10 then changed
          else
            let keepLen := max 2 changed.length
            fText.chars.drop (fText.chars.length - keepLen)
        match CleanText.ofChars? keepChars with
        | some c => if c.isEmpty then fText else c
        | none => fText
    concatCleanLinear [sText, enDashClean, suffixText]

/-- CMOS 18th §13.23 omits `p.` / `pp.` before page numbers in notes, bibliography, and author-date citations. -/
def formatChicagoLocator : Locator → CleanText
  | .single p => CleanText.ofNat p
  | .numericRange s f => formatInclusiveRangeChicago s f
  | .alphaRange s f => concatCleanLinear [s, enDashClean, f]
  | .roman v => normalizeToEnDashes v
  | .list ps => intercalateCleanLinear (ct ", ") (ps.map normalizeToEnDashes)
  | .articleNumber num => CleanText.append (ct "article ") num
  | .para s none => CleanText.append (ct "para. ") (CleanText.ofNat s)
  | .para s (some f) =>
    concatCleanLinear [ct "paras. ", formatInclusiveRangeChicago s f]
  | .statute pin => pin
  | .timestamp ts => ts
  | .actSceneLine act scene line => concatCleanLinear [act, ct ".", scene, ct ".", line]
  | .custom text => text

def formatOptChicagoLocator (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l => if l.isValid then some (formatChicagoLocator l) else none

private def stripPrefixesCI (prefixes : List (List Char)) (t : CleanText) : Option CleanText :=
  let t1 := Title.trimCollapseClean t
  let low := t1.chars.map Title.asciiToLower
  let trimmed := match prefixes.find? (fun p => listHasPrefix low p) with
    | some p => (t1.chars.drop p.length).dropWhile isUnicodeWhitespace
    | none => t1.chars
  match CleanText.ofChars? trimmed with
  | some c =>
    let c' := stripStrayTrailingPeriod (Title.trimCollapseClean c)
    if c'.isEmpty then none else some c'
  | none => none

def cleanVolumeNum? (v : CleanText) : Option CleanText :=
  stripPrefixesCI (["volumes ", "volume ", "vols.", "vols ", "vol.", "vol "].map String.toList) v

def cleanIssueNum? (i : CleanText) : Option CleanText :=
  stripPrefixesCI (["issue ", "iss.", "iss ", "no.", "no ", "#"].map String.toList) i

def cleanChapterNum? (c : CleanText) : Option CleanText :=
  stripPrefixesCI (["chapter ", "chap.", "chap ", "ch.", "ch "].map String.toList) c

private def isEditionSuffixWord (cs : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  low == "ed".toList || low == "ed.".toList ||
  low == "edn".toList || low == "edn.".toList ||
  low == "edition".toList

private def isFirstEditionText (t : CleanText) : Bool :=
  let low := (stripTrailingDotClean t).chars.map Title.asciiToLower
  low == "1".toList || low == "1st".toList || low == "first".toList ||
  low == "1st ed".toList || low == "1st edn".toList || low == "first edition".toList

def formatEditionChicago? (e : CleanText) : Option CleanText :=
  let t0 := stripTrailingWhere isTrailingNoiseChar (Title.trimCollapseClean e)
  let t := stripTrailingWhere isTrailingNoiseChar (stripStrayTrailingPeriod t0)
  if t.isEmpty || isFirstEditionText t then none
  else
    let digits := t.chars.takeWhile isAsciiDigit
    let rest := t.chars.drop digits.length
    match parseAsciiNat? digits (some 18) with
    | some n =>
      if n == 0 then none
      else
        let lowRest := rest.map Title.asciiToLower
        let afterOrd :=
          if listHasPrefix lowRest "st".toList || listHasPrefix lowRest "nd".toList ||
             listHasPrefix lowRest "rd".toList || listHasPrefix lowRest "th".toList then
            some (rest.drop 2)
          else if rest.isEmpty || rest.head? == some ' ' || rest == ['.'] then some rest
          else none
        match afterOrd with
        | some tail =>
          let tailTrim := (tail.dropWhile isUnicodeWhitespace).reverse.dropWhile
            (fun c => c == '.' || isUnicodeWhitespace c) |>.reverse
          if tailTrim.isEmpty || isEditionSuffixWord tailTrim then
            if n == 1 then none
            else some (concatCleanLinear [CleanText.ofNat n, ordinalSuffix n, ct " ed."])
          else some t0
        | none => some t0
    | none => some t0

/-- CMOS 18th §14.30–14.31: include place of publication only for books published before 1900. -/
def shouldEmitPlace : DateStatus → Bool
  | .published d | .advanceOnline d => 0 < d.year && d.year < 1900
  | .noDate | .forthcoming | .inPress => false

def formatPlacePublisherChicago (ds : DateStatus) (place pub : Option CleanText) : Option CleanText :=
  let bOpt := pub.map stripTrailingCommasClean |>.bind (fun t => if t.isEmpty then none else some t)
  if shouldEmitPlace ds then
    let pOpt := place.map stripTrailingCommasClean |>.bind (fun t => if t.isEmpty then none else some t)
    match pOpt, bOpt with
    | some p, some b => some (concatCleanLinear [p, ct ": ", b])
    | some p, none => some p
    | none, some b => some b
    | none, none => none
  else
    bOpt

theorem formatPlacePublisherChicago_of_not_emit (ds : DateStatus) (place pub : Option CleanText)
    (h : shouldEmitPlace ds = false) :
    formatPlacePublisherChicago ds place pub =
      (pub.map stripTrailingCommasClean |>.bind (fun t => if t.isEmpty then none else some t)) := by
  unfold formatPlacePublisherChicago
  simp [h]

def hasVolAndIssue (r : Chicago18Record) : Bool :=
  (r.volume.bind cleanVolumeNum?).isSome && (r.issue.bind cleanIssueNum?).isSome

end CampCite.Chicago18.FormatText
