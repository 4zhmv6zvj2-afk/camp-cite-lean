import CampCite.Core
import CampCite.IEEE.Section

namespace CampCite.IEEE.FormatText

open CampCite.Core

private theorem isCleanChars_flatMap_chars (xs : List CleanText) :
    isCleanChars (xs.flatMap CleanText.chars) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, isCleanChars_append, x.clean, ih, Bool.and_self]

def concatCleanLinear (xs : List CleanText) : CleanText :=
  ⟨xs.flatMap CleanText.chars, isCleanChars_flatMap_chars xs⟩

private def intersperseClean (sep : CleanText) : List CleanText → List CleanText
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: intersperseClean sep xs

def intercalateCleanLinear (sep : CleanText) (xs : List CleanText) : CleanText :=
  concatCleanLinear (intersperseClean sep xs)

def stripTrailingCommasClean (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => c == ',' || isUnicodeWhitespace c) t

def stripTrailingDotsClean (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => c == '.' || isUnicodeWhitespace c) t

def stripTrailingCommasAndDotsClean (t : CleanText) : CleanText :=
  stripTrailingWhere (fun c => c == ',' || c == '.' || isUnicodeWhitespace c) t

def stripStrayTrailingPeriod (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  match t1.chars.reverse with
  | '.' :: '.' :: '.' :: _ => t1
  | '.' :: '.' :: _ => stripTrailingDotsClean t1
  | '.' :: _ => stripTrailingDotClean t1
  | _ => t1

def isLetterChar (c : Char) : Bool :=
  isAsciiAlpha c || c.toNat >= 0xC0

def isDashChar (c : Char) : Bool :=
  c == '-' || c == '‐' || c == '‑' || c == '‒' || c == '–' || c == '—'

private def toAsciiHyphenChar (c : Char) : Char :=
  if isDashChar c then '-' else c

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

private theorem toAsciiHyphenChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (toAsciiHyphenChar c) = false := by
  unfold toAsciiHyphenChar; split
  . rfl
  . exact h

private theorem toEnDashChar_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (toEnDashChar c) = false := by
  unfold toEnDashChar; split
  . rfl
  . exact h

def normalizeToAsciiHyphens (t : CleanText) : CleanText :=
  ⟨t.chars.map toAsciiHyphenChar, map_char_clean toAsciiHyphenChar toAsciiHyphenChar_clean t.chars t.clean⟩

def normalizeToEnDashes (t : CleanText) : CleanText :=
  ⟨t.chars.map toEnDashChar, map_char_clean toEnDashChar toEnDashChar_clean t.chars t.clean⟩

def unicodeToUpper (c : Char) : Char :=
  let n := c.toNat
  if 0x61 <= n && n <= 0x7A then Char.ofNat (n - 32)
  else if (0xE0 <= n && n <= 0xF6) || (0xF8 <= n && n <= 0xFE) then Char.ofNat (n - 32)
  else if n == 0xFF then Char.ofNat 0x178
  else if (0x101 <= n && n <= 0x12F && n % 2 == 1) ||
          (0x133 <= n && n <= 0x137 && n % 2 == 1) ||
          (0x13A <= n && n <= 0x148 && n % 2 == 0) ||
          (0x14B <= n && n <= 0x177 && n % 2 == 1) ||
          (0x17A <= n && n <= 0x17E && n % 2 == 0) then
    Char.ofNat (n - 1)
  else c

private theorem isForbiddenControl_of_upper_bounds (m : Nat)
    (hm : (0x41 <= m ∧ m <= 0x5A) ∨ (0xC0 <= m ∧ m <= 0xFE) ∨ (0x100 <= m ∧ m <= 0x17E)) :
    isForbiddenControl (Char.ofNat m) = false := by
  have hv : (Char.ofNat m).toNat = m := by
    have hvalid : Nat.isValidChar m := by unfold Nat.isValidChar; omega
    simp [Char.ofNat, Char.ofNatAux, hvalid, Char.toNat]
  unfold isForbiddenControl
  rw [hv]
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

theorem unicodeToUpper_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (unicodeToUpper c) = false := by
  unfold unicodeToUpper
  dsimp only
  split
  . next h1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact isForbiddenControl_of_upper_bounds (c.toNat - 32) (by omega)
  . split
    . next h2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact isForbiddenControl_of_upper_bounds (c.toNat - 32) (by omega)
    . split
      . exact isForbiddenControl_of_upper_bounds 0x178 (by omega)
      . split
        . next h4 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
          exact isForbiddenControl_of_upper_bounds (c.toNat - 1) (by omega)
        . exact h

def capitalizeFirstChar (t : CleanText) : CleanText :=
  mapFirstCharClean unicodeToUpper unicodeToUpper_clean t

private def isStackedInitialsToken (cs : List Char) : Bool :=
  let n := cs.length
  if n < 2 || n > 5 || !cs.all isAsciiUpper then false
  else if n == 2 then true
  else !cs.any (fun c => c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U' || c == 'Y')

private def firstLetterUpperDot? (cs : List Char) : Option CleanText :=
  match cs.find? isLetterChar with
  | none => none
  | some c => CleanText.ofChars? [unicodeToUpper c, '.']

private def isDigraphInitial (cs : List Char) : Bool :=
  match cs with
  | [c1, c2] => isAsciiUpper c1 && isAsciiLower c2
  | _ => false

private def formatInitialPiece (hadDot : Bool) (p : CleanText) : List CleanText :=
  if isStackedInitialsToken p.chars then
    p.chars.filterMap (fun c => CleanText.ofChars? [c, '.'])
  else if hadDot && isDigraphInitial p.chars then
    [CleanText.append p (ct ".")]
  else
    match firstLetterUpperDot? p.chars with
    | some l => [l]
    | none => []

private def expandWordToDottedInitials (w : CleanText) : List CleanText :=
  if w.chars.any isDashChar then
    let norm := normalizeToAsciiHyphens w
    let parts := splitOnCharClean '-' true norm
    let dotted := parts.filterMap fun p =>
      let clean := stripTrailingDotsClean p
      if p.chars.contains '.' && isDigraphInitial clean.chars then
        some (CleanText.append clean (ct "."))
      else
        firstLetterUpperDot? clean.chars
    if dotted.isEmpty then [] else [intercalateCleanLinear (ct "-") dotted]
  else if w.chars.contains '.' then
    let pieces := splitOnCharClean '.' true w
    pieces.flatMap (formatInitialPiece true)
  else
    formatInitialPiece false w

def formatInitialsIEEE (raw : CleanText) : CleanText :=
  let toks := (splitWordsClean raw).flatMap expandWordToDottedInitials
  intercalateCleanLinear (ct " ") toks

def normalizePersonIEEE (p : Person) : Person :=
  let p' := Core.FormatNormalize.normalizePerson p
  { p' with
    surname := stripTrailingCommasClean p'.surname
    initials := stripTrailingCommasClean p'.initials }

def normalizeOrgIEEE (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripTrailingCommasClean o'.name
    parentName := o'.parentName.map stripTrailingCommasClean }

def personIEEE (p : Person) : CleanText :=
  let p' := normalizePersonIEEE p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let parts :=
      ([if p'.surname.isEmpty then none else some p'.surname,
        if p'.initials.isEmpty then none else some p'.initials,
        p'.suffix]).filterMap id
    intercalateCleanLinear (ct " ") parts
  else
    let inits := formatInitialsIEEE p'.initials
    let parts :=
      ([if inits.isEmpty then none else some inits,
        p'.particle,
        if p'.surname.isEmpty then none else some p'.surname,
        p'.suffix]).filterMap id
    intercalateCleanLinear (ct " ") parts

def contributorIEEE : Contributor → CleanText
  | .person p => personIEEE p
  | .organisation o => (normalizeOrgIEEE o).name

def personNarrativeSurname (p : Person) : CleanText :=
  let p' := normalizePersonIEEE p
  if p'.isMononym || p'.isStaticOrder then p'.surname
  else
    match p'.particle with
    | none => p'.surname
    | some part =>
      if p'.surname.isEmpty then part
      else concatCleanLinear [part, ct " ", p'.surname]

def contributorNarrativeName : Contributor → CleanText
  | .person p => personNarrativeSurname p
  | .organisation o => (normalizeOrgIEEE o).name

def endsWithQuestionOrBang (t : CleanText) : Bool :=
  match t.chars.reverse.dropWhile isUnicodeWhitespace with
  | '?' :: _ | '!' :: _ => true
  | _ => false

def quoteWithComma (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else concatCleanLinear [ct "\"", body, ct ",\""]

def quoteWithPeriod (t : CleanText) : CleanText :=
  let body := stripTrailingCommasClean (stripStrayTrailingPeriod t)
  if body.isEmpty then CleanText.empty
  else if endsWithQuestionOrBang body then
    concatCleanLinear [ct "\"", body, ct "\""]
  else
    concatCleanLinear [ct "\"", body, ct ".\""]

private def preservePlainWord : TitleToken → TitleToken
  | .plainWord w => .properNoun w
  | tok => tok

private def isSubtitleBreakToken : TitleToken → Bool
  | .punct p => p.chars == [':'] || p.chars == ['?'] || p.chars == ['!'] || p.chars == ['—']
  | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
    match w.chars.getLast? with
    | some ':' | some '?' | some '!' | some '—' => true
    | _ => false

private def capAfterSubtitleBreaks (toks : List TitleToken) : List TitleToken :=
  let rec go (capNext : Bool) : List TitleToken → List TitleToken
    | [] => []
    | tok :: rest =>
      let tok' :=
        if capNext then
          match tok with
          | .plainWord w => .properNoun (Title.capitalizeClean w)
          | other => other
        else tok
      let nextCap :=
        if isSubtitleBreakToken tok then true
        else match tok with
          | .punct _ => capNext
          | _ => false
      tok' :: go nextCap rest
  go false toks

def renderTitleSentenceIEEE (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  let wt' : WorkTitle :=
    if preserveCase then { tokens := wt.tokens.map preservePlainWord }
    else { tokens := capAfterSubtitleBreaks wt.tokens }
  stripStrayTrailingPeriod wt'.renderSentenceCase

def renderTitleCaseIEEE (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  let wt' : WorkTitle :=
    if preserveCase then { tokens := wt.tokens.map preservePlainWord }
    else { tokens := capAfterSubtitleBreaks wt.tokens }
  stripStrayTrailingPeriod wt'.renderTitleCase

def formatIEEELocator : Locator → CleanText
  | .single p => concatCleanLinear [ct "p. ", CleanText.ofNat p]
  | .numericRange s f =>
    concatCleanLinear [ct "pp. ", CleanText.ofNat s, enDashClean, CleanText.ofNat f]
  | .alphaRange s f =>
    concatCleanLinear [ct "pp. ", s, enDashClean, f]
  | .roman v =>
    let vn := normalizeToEnDashes v
    if vn.chars.contains '–' then CleanText.append (ct "pp. ") vn
    else CleanText.append (ct "p. ") vn
  | .list ps =>
    let psNorm := ps.map normalizeToEnDashes
    let joined := intercalateCleanLinear (ct ", ") psNorm
    let isPlural := psNorm.length > 1 || psNorm.any (fun p => p.chars.contains '–')
    if isPlural then CleanText.append (ct "pp. ") joined
    else CleanText.append (ct "p. ") joined
  | .articleNumber num => CleanText.append (ct "Art. no. ") num
  | .para s none => CleanText.append (ct "para. ") (CleanText.ofNat s)
  | .para s (some f) =>
    concatCleanLinear [ct "paras. ", CleanText.ofNat s, enDashClean, CleanText.ofNat f]
  | .statute pin => pin
  | .timestamp ts => ts
  | .actSceneLine act scene line => concatCleanLinear [act, ct ".", scene, ct ": ", line]
  | .custom text => text

def formatOptIEEELocator (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l => if l.isValid then some (formatIEEELocator l) else none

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

def cleanPartLabel? (p : CleanText) : Option CleanText :=
  stripPrefixesCI (["part ", "pt.", "pt "].map String.toList) p

def cleanChapterNum? (c : CleanText) : Option CleanText :=
  stripPrefixesCI (["chapter ", "chap.", "chap ", "ch.", "ch "].map String.toList) c

def cleanSectionNum? (s : CleanText) : Option CleanText :=
  stripPrefixesCI (["section ", "sect.", "sect ", "sec.", "sec "].map String.toList) s

def cleanArticleNum? (a : CleanText) : Option CleanText :=
  stripPrefixesCI
    (["article no.", "article number ", "article ", "art. no.", "art no.", "art.", "art "].map String.toList) a

private def isEditionSuffixWord (cs : List Char) : Bool :=
  let low := cs.map Title.asciiToLower
  low == "ed".toList || low == "ed.".toList ||
  low == "edn".toList || low == "edn.".toList ||
  low == "edition".toList

private def isFirstEditionText (t : CleanText) : Bool :=
  let low := (stripTrailingDotClean t).chars.map Title.asciiToLower
  low == "1".toList || low == "1st".toList || low == "first".toList ||
  low == "1st ed".toList || low == "1st edn".toList || low == "first edition".toList

def formatEditionIEEE? (e : CleanText) : Option CleanText :=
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

end CampCite.IEEE.FormatText
