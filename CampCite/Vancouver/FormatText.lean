import CampCite.Core
import CampCite.Vancouver.Section

namespace CampCite.Vancouver.FormatText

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

def isLetterChar (c : Char) : Bool :=
  isAsciiAlpha c || c.toNat >= 0xC0

def isDashChar (c : Char) : Bool :=
  c == '-' || c == '‐' || c == '‑' || c == '‒' || c == '–' || c == '—'

private def toAsciiHyphenChar (c : Char) : Char :=
  if isDashChar c then '-' else c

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

def normalizeToAsciiHyphens (t : CleanText) : CleanText :=
  ⟨t.chars.map toAsciiHyphenChar, map_char_clean toAsciiHyphenChar toAsciiHyphenChar_clean t.chars t.clean⟩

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

private def isStackedInitialsPiece (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length <= 5 && cs.all isAsciiUpper

private def extractPieceInitials (p : CleanText) : List CleanText :=
  if isStackedInitialsPiece p.chars then
    [p]
  else
    match p.chars.find? isLetterChar with
    | some c =>
      match CleanText.ofChars? [unicodeToUpper c] with
      | some l => [l]
      | none => []
    | none => []

private def expandWordToInitials (w : CleanText) : List CleanText :=
  let norm := normalizeToAsciiHyphens w
  let dashParts := splitOnCharClean '-' true norm
  dashParts.flatMap fun dp =>
    (splitOnCharClean '.' true dp).flatMap extractPieceInitials

/-- NLM Citing Medicine 2nd ed. Ch. 1: undotted, unspaced uppercase initials (`"N. R."` -> `"NR"`). -/
def formatInitialsVancouver (raw : CleanText) : CleanText :=
  concatCleanLinear ((splitWordsClean raw).flatMap expandWordToInitials)

def normalizePersonVancouver (p : Person) : Person :=
  { p with
    surname := stripTrailingCommasClean (Title.trimCollapseClean p.surname)
    initials := stripTrailingCommasClean (Title.trimCollapseClean p.initials)
    particle := Core.FormatNormalize.optTrimNonBlank p.particle
    suffix := Core.FormatNormalize.optTrimNonBlank p.suffix }

def personVancouverFromNormalized (p' : Person) : CleanText :=
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then personStaticOrderName p' (ct " ")
  else
    let inits := formatInitialsVancouver p'.initials
    let parts :=
      ([p'.particle,
        if p'.surname.isEmpty then none else some p'.surname,
        if inits.isEmpty then none else some inits,
        p'.suffix]).filterMap id
    intercalateCleanLinear (ct " ") parts

def personVancouver (p : Person) : CleanText :=
  personVancouverFromNormalized (normalizePersonVancouver p)

def contributorVancouver : Contributor → CleanText
  | .person p => personVancouver p
  | .organisation o => stripTrailingCommasClean (Title.trimCollapseClean o.name)

def personNarrativeSurname (p : Person) : CleanText :=
  let rawSurname := Title.trimCollapseClean p.surname
  if rawSurname.isEmpty then CleanText.empty
  else
    let surname := stripTrailingCommasClean rawSurname
    if p.isMononym || p.isStaticOrder then surname
    else
      match Core.FormatNormalize.optTrimNonBlank p.particle with
      | none => surname
      | some part =>
        if surname.isEmpty then part
        else concatCleanLinear [part, ct " ", surname]

def contributorNarrativeName : Contributor → CleanText
  | .person p => personNarrativeSurname p
  | .organisation o => stripTrailingCommasClean (Title.trimCollapseClean o.name)

/-- ICMJE / Citing Medicine 2nd ed.: list up to 6 authors; 7+ lists first 6 followed by `, et al.`. -/
def joinNamesVancouver (hasEtAl : Bool) (names : List CleanText) : CleanText :=
  let items := names.filter (fun n => !n.isEmpty)
  if items.isEmpty then CleanText.empty
  else if items.length > 6 then
    CleanText.append (intercalateCleanLinear (ct ", ") (items.take 6)) (ct ", et al.")
  else if hasEtAl then
    CleanText.append (intercalateCleanLinear (ct ", ") items) (ct ", et al.")
  else
    intercalateCleanLinear (ct ", ") items

def joinContributorsVancouver (hasEtAl : Bool) (cs : List Contributor) : CleanText :=
  joinNamesVancouver hasEtAl (cs.map contributorVancouver)

def formatRoleContributorsVancouver (hasEtAl : Bool) (sing plural : CleanText)
    (cs : List Contributor) : Option CleanText :=
  let items := (cs.map contributorVancouver).filter (fun n => !n.isEmpty)
  match items with
  | [] => none
  | [a] =>
    if hasEtAl then some (concatCleanLinear [a, ct ", et al., ", plural])
    else some (concatCleanLinear [a, ct ", ", sing])
  | _ =>
    let joined := joinNamesVancouver hasEtAl items
    some (concatCleanLinear [joined, ct ", ", plural])

def formatEditorsVancouver (hasEtAl : Bool) (cs : List Contributor) : Option CleanText :=
  formatRoleContributorsVancouver hasEtAl (ct "editor") (ct "editors") cs

def formatTranslatorsVancouver (hasEtAl : Bool) (cs : List Contributor) : Option CleanText :=
  formatRoleContributorsVancouver hasEtAl (ct "translator") (ct "translators") cs

private def preservePlainWord : TitleToken → TitleToken
  | .plainWord w => .properNoun w
  | tok => tok

def renderTitleSentenceVancouver (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  let wt' : WorkTitle :=
    if preserveCase then { tokens := wt.tokens.map preservePlainWord }
    else wt
  stripStrayTrailingPeriod wt'.renderSentenceCase

def dropCommonPrefix : List Char → List Char → List Char
  | [], ys => ys
  | _, [] => []
  | x :: xs, y :: ys => if x == y then dropCommonPrefix xs ys else y :: ys

private theorem dropCommonPrefix_clean (xs ys : List Char) (hy : isCleanChars ys = true) :
    isCleanChars (dropCommonPrefix xs ys) = true := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hy
      unfold dropCommonPrefix
      split
      . exact ih ys hy.2
      . simp only [isCleanChars, List.all_cons, hy.1, hy.2, Bool.and_self]

/-- Strict NLM minimal page elision: `284-7`, `1151-68`, `100-5`, `112-9`, `98-102`, `284-284` -> `284`. -/
def elidePageRange (start finish : Nat) : CleanText :=
  let sTxt := CleanText.ofNat start
  if start == finish then sTxt
  else
    let fTxt := CleanText.ofNat finish
    if start > finish || sTxt.chars.length != fTxt.chars.length then
      concatCleanLinear [sTxt, ct "-", fTxt]
    else
      let tail : CleanText := ⟨dropCommonPrefix sTxt.chars fTxt.chars,
        dropCommonPrefix_clean sTxt.chars fTxt.chars fTxt.clean⟩
      if tail.isEmpty then sTxt
      else concatCleanLinear [sTxt, ct "-", tail]

def formatBarePagesVancouver : Locator → CleanText
  | .single p => CleanText.ofNat p
  | .numericRange s f => elidePageRange s f
  | .alphaRange s f => concatCleanLinear [s, ct "-", f]
  | .roman v => normalizeToAsciiHyphens v
  | .list ps => intercalateCleanLinear (ct ", ") (ps.map normalizeToAsciiHyphens)
  | .articleNumber num => num
  | .para s none => CleanText.append (ct "para. ") (CleanText.ofNat s)
  | .para s (some f) => CleanText.append (ct "paras. ") (elidePageRange s f)
  | .statute pin => pin
  | .timestamp ts => ts
  | .actSceneLine act scene line => concatCleanLinear [act, ct ".", scene, ct ":", line]
  | .custom text => text

def formatBookPagesVancouver : Locator → CleanText
  | l@(.single _) | l@(.numericRange _ _) | l@(.alphaRange _ _) | l@(.roman _) | l@(.list _) =>
    CleanText.append (ct "p. ") (formatBarePagesVancouver l)
  | l => formatBarePagesVancouver l

def formatOptBarePagesVancouver (loc : Option Locator) : Option CleanText :=
  loc.bind fun l => if l.isValid then some (formatBarePagesVancouver l) else none

def formatOptBookPagesVancouver (loc : Option Locator) : Option CleanText :=
  loc.bind fun l => if l.isValid then some (formatBookPagesVancouver l) else none

def formatInTextLocatorVancouver : Locator → CleanText
  | .articleNumber num => CleanText.append (ct "article ") num
  | l => formatBookPagesVancouver l

def formatOptInTextLocatorVancouver (loc : Option Locator) : Option CleanText :=
  loc.bind fun l => if l.isValid then some (formatInTextLocatorVancouver l) else none

def stripPrefixesCI (prefixes : List (List Char)) (t : CleanText) : Option CleanText :=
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

def cleanSupplement? (s : CleanText) : Option CleanText :=
  stripPrefixesCI (["supplement ", "suppl.", "suppl ", "supp.", "supp "].map String.toList) s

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

def formatEditionVancouver? (e : CleanText) : Option CleanText :=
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

end CampCite.Vancouver.FormatText
