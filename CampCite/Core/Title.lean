import CampCite.Core.CleanText

namespace CampCite.Core

inductive TitleToken where
  | plainWord (text : CleanText)
  | properNoun (text : CleanText)
  | acronym (text : CleanText)
  | quotedSpan (text : CleanText)
  | punct (text : CleanText)
  deriving DecidableEq, Repr

structure WorkTitle where
  tokens : List TitleToken
  deriving DecidableEq, Repr

structure ContainerTitle where
  text : CleanText
  deriving DecidableEq, Repr

namespace Title

def asciiToLower (c : Char) : Char :=
  match c with
  | 'A' => 'a' | 'B' => 'b' | 'C' => 'c' | 'D' => 'd' | 'E' => 'e' | 'F' => 'f'
  | 'G' => 'g' | 'H' => 'h' | 'I' => 'i' | 'J' => 'j' | 'K' => 'k' | 'L' => 'l'
  | 'M' => 'm' | 'N' => 'n' | 'O' => 'o' | 'P' => 'p' | 'Q' => 'q' | 'R' => 'r'
  | 'S' => 's' | 'T' => 't' | 'U' => 'u' | 'V' => 'v' | 'W' => 'w' | 'X' => 'x'
  | 'Y' => 'y' | 'Z' => 'z' | _ => c

def asciiToUpper (c : Char) : Char :=
  match c with
  | 'a' => 'A' | 'b' => 'B' | 'c' => 'C' | 'd' => 'D' | 'e' => 'E' | 'f' => 'F'
  | 'g' => 'G' | 'h' => 'H' | 'i' => 'I' | 'j' => 'J' | 'k' => 'K' | 'l' => 'L'
  | 'm' => 'M' | 'n' => 'N' | 'o' => 'O' | 'p' => 'P' | 'q' => 'Q' | 'r' => 'R'
  | 's' => 'S' | 't' => 'T' | 'u' => 'U' | 'v' => 'V' | 'w' => 'W' | 'x' => 'X'
  | 'y' => 'Y' | 'z' => 'Z' | _ => c

private theorem asciiToLower_preserves_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (asciiToLower c) = false := by
  unfold asciiToLower
  split <;> first | rfl | exact h

private theorem asciiToUpper_preserves_clean (c : Char) (h : isForbiddenControl c = false) :
    isForbiddenControl (asciiToUpper c) = false := by
  unfold asciiToUpper
  split <;> first | rfl | exact h

private theorem map_preserves_clean (f : Char → Char)
    (hf : ∀ c, isForbiddenControl c = false → isForbiddenControl (f c) = false)
    (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map f) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hHead : (!isForbiddenControl (f c)) = true := by
      rw [hf c h.1]; rfl
    simp only [isCleanChars, List.map_cons, List.all_cons, hHead, Bool.true_and]
    exact ih h.2

def lowerClean (t : CleanText) : CleanText :=
  ⟨t.chars.map asciiToLower,
    map_preserves_clean asciiToLower asciiToLower_preserves_clean t.chars t.clean⟩

private def isLeadingOpenDelim (c : Char) : Bool :=
  c == '(' || c == '[' || c == '{' || c == '\'' || c == '"' || c == '“' || c == '‘'

private def capitalizeCharsGo (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: cs =>
    if isLeadingOpenDelim c then capitalizeCharsGo (c :: acc) cs
    else List.reverseAux acc (asciiToUpper c :: cs.map asciiToLower)

private theorem isCleanChars_reverseAux (acc tail : List Char)
    (hAcc : isCleanChars acc = true) (hTail : isCleanChars tail = true) :
    isCleanChars (List.reverseAux acc tail) = true := by
  induction acc generalizing tail with
  | nil => exact hTail
  | cons a rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hAcc
    exact ih (a :: tail) hAcc.2
      (by simp only [isCleanChars, List.all_cons, hAcc.1, Bool.true_and]; exact hTail)

private theorem capitalizeCharsGo_preserves_clean (acc cs : List Char)
    (hAcc : isCleanChars acc = true) (hCs : isCleanChars cs = true) :
    isCleanChars (capitalizeCharsGo acc cs) = true := by
  induction cs generalizing acc with
  | nil =>
    unfold capitalizeCharsGo
    exact isCleanChars_reverseAux acc [] hAcc rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hCs
    unfold capitalizeCharsGo
    by_cases ho : isLeadingOpenDelim c = true
    . simp only [ho, ↓reduceIte]
      have hAcc' : isCleanChars (c :: acc) = true := by
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hCs.1, hAcc⟩
      exact ih (c :: acc) hAcc' hCs.2
    . simp only [ho, Bool.false_eq_true, ↓reduceIte]
      have hHead : (!isForbiddenControl (asciiToUpper c)) = true := by
        rw [asciiToUpper_preserves_clean c hCs.1]; rfl
      have hTail : isCleanChars (asciiToUpper c :: rest.map asciiToLower) = true := by
        simp only [isCleanChars, List.all_cons, hHead, Bool.true_and]
        exact map_preserves_clean asciiToLower asciiToLower_preserves_clean rest hCs.2
      exact isCleanChars_reverseAux acc (asciiToUpper c :: rest.map asciiToLower) hAcc hTail

private def capitalizeChars (cs : List Char) : List Char :=
  capitalizeCharsGo [] cs

def capitalizeClean (t : CleanText) : CleanText :=
  ⟨capitalizeChars t.chars, capitalizeCharsGo_preserves_clean [] t.chars rfl t.clean⟩

def isClosingOrAttachedPunct (cs : List Char) : Bool :=
  match cs with
  | [':'] | [','] | [';'] | ['.'] | ['?'] | ['!'] | [')'] | [']']
  | ['”'] | ['’'] | ['-'] | ['—'] | ['.', '.', '.'] | ['…'] => true
  | _ => false

def isOpeningPunct (cs : List Char) : Bool :=
  match cs with
  | ['('] | ['['] | ['“'] | ['‘'] | ['—'] => true
  | _ => false

private def spaceClean : CleanText := CleanText.mkClean " "

def needsLeadingSpace (prevIsOpen : Bool) (tok : TitleToken) : Bool :=
  if prevIsOpen then false
  else
    match tok with
    | .punct p => !isClosingOrAttachedPunct p.chars
    | _ => true

def renderTokenSentence (isFirst : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w => if isFirst then capitalizeClean w else lowerClean w
  | .properNoun w => w
  | .acronym w => w
  | .quotedSpan w => w
  | .punct p => p

private def minorTitleWords : List (List Char) :=
  ["a", "an", "and", "as", "at", "but", "by", "for", "from", "in", "into",
   "nor", "of", "on", "or", "over", "per", "the", "to", "up", "via", "with"].map String.toList

def renderTokenTitleCase (isFirst : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w =>
    let low := lowerClean w
    if isFirst || !minorTitleWords.contains low.chars then capitalizeClean w else low
  | .properNoun w => w
  | .acronym w => w
  | .quotedSpan w => w
  | .punct p => p

abbrev isSpaceChar (c : Char) : Bool :=
  isUnicodeWhitespace c

private def trimCollapseGo (inWord pendingSpace : Bool) (acc : List Char) :
    List Char → List Char
  | [] => acc.reverse
  | c :: cs =>
    if isSpaceChar c then
      if inWord then trimCollapseGo true true acc cs
      else trimCollapseGo false false acc cs
    else
      let acc' := if pendingSpace then c :: ' ' :: acc else c :: acc
      trimCollapseGo true false acc' cs

def trimCollapseChars (cs : List Char) : List Char :=
  trimCollapseGo false false [] cs

private theorem isCleanChars_reverse (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars cs.reverse = true := by
  simp only [isCleanChars, List.all_reverse] at h ⊢
  exact h

private theorem trimCollapseGo_clean (inWord pendingSpace : Bool) (acc cs : List Char)
    (hAcc : isCleanChars acc = true) (h : isCleanChars cs = true) :
    isCleanChars (trimCollapseGo inWord pendingSpace acc cs) = true := by
  induction cs generalizing inWord pendingSpace acc with
  | nil => exact isCleanChars_reverse acc hAcc
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    unfold trimCollapseGo
    by_cases hs : isSpaceChar c = true
    . simp only [hs, ↓reduceIte]
      cases inWord
      . exact ih false false acc hAcc h.2
      . exact ih true true acc hAcc h.2
    . simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases pendingSpace
      . exact ih true false (c :: acc)
          (by simp only [isCleanChars, List.all_cons, h.1, Bool.true_and]; exact hAcc) h.2
      . have hSp : (!isForbiddenControl ' ') = true := by decide
        exact ih true false (c :: ' ' :: acc)
          (by simp only [isCleanChars, List.all_cons, h.1, hSp, Bool.true_and]; exact hAcc) h.2

theorem trimCollapseChars_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (trimCollapseChars cs) = true :=
  trimCollapseGo_clean false false [] cs rfl h

abbrev isBlankClean (t : CleanText) : Bool :=
  CleanText.isBlank t

private def needsTrimCharsAux (inWord prevSpace : Bool) : List Char → Bool
  | [] => prevSpace
  | c :: cs =>
    if c == ' ' then
      if !inWord || prevSpace then true
      else needsTrimCharsAux true true cs
    else if isSpaceChar c then true
    else needsTrimCharsAux true false cs

def trimCollapseClean (t : CleanText) : CleanText :=
  if CleanText.isBlank t then CleanText.empty
  else if needsTrimCharsAux false false t.chars then
    ⟨trimCollapseChars t.chars, trimCollapseChars_clean t.chars t.clean⟩
  else
    t

def isDanglingEndPunct (c : Char) : Bool :=
  c == ':' || c == ',' || c == ';'

theorem isCleanChars_dropWhile (p : Char → Bool) (cs : List Char)
    (h : isCleanChars cs = true) : isCleanChars (cs.dropWhile p) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    unfold List.dropWhile
    cases p c
    . simp only [isCleanChars, List.all_cons, h.1, h.2, Bool.and_self]
    . exact ih h.2

def stripTrailingDanglingClean (t : CleanText) : CleanText :=
  let pred := fun c => isDanglingEndPunct c || isSpaceChar c
  match t.chars.getLast? with
  | some c =>
    if pred c then
      let trimmed := (t.chars.reverse.dropWhile pred).reverse
      ⟨trimmed, isCleanChars_reverse _ (isCleanChars_dropWhile pred _ (isCleanChars_reverse _ t.clean))⟩
    else t
  | none => t

def isPunctOnlyChar (c : Char) : Bool :=
  isBlankChar c ||
  c == '.' || c == ',' || c == ':' || c == ';' || c == '!' || c == '?' ||
  c == '-' || c == '–' || c == '—' || c == '\'' || c == '"' ||
  c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}'

def hasSubstantiveToken (toks : List TitleToken) : Bool :=
  toks.any fun tok =>
    match tok with
    | .punct _ => false
    | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
      w.chars.any (fun c => !isPunctOnlyChar c)

def normalizeToken (tok : TitleToken) : Option TitleToken :=
  match tok with
  | .plainWord w =>
    let w' := trimCollapseClean w
    if w'.isEmpty then none else some (.plainWord w')
  | .properNoun w =>
    let w' := trimCollapseClean w
    if w'.isEmpty then none else some (.properNoun w')
  | .acronym w =>
    let w' := trimCollapseClean w
    if w'.isEmpty then none else some (.acronym w')
  | .quotedSpan w =>
    let w' := trimCollapseClean w
    if w'.isEmpty then none else some (.quotedSpan w')
  | .punct p =>
    let p' := trimCollapseClean p
    if p'.isEmpty then none else some (.punct p')

def isStraightDoubleQuote : TitleToken → Bool
  | .punct p => p.chars == ['"']
  | _ => false

def isStraightSingleQuote : TitleToken → Bool
  | .punct p => p.chars == ['\'']
  | _ => false

private def isSentenceEndToken : TitleToken → Bool
  | .punct p => p.chars == ['?'] || p.chars == ['!']
  | .plainWord w | .properNoun w | .acronym w | .quotedSpan w =>
    match w.chars.getLast? with
    | some '?' | some '!' => true
    | _ => false

private def joinTokens (renderTok : Bool → TitleToken → CleanText)
    (toks : List TitleToken) : CleanText :=
  let rec collect (firstWord hasPrev prevOpen inDQuote inSQuote : Bool)
      (revAcc : List CleanText) : List TitleToken → List CleanText
    | [] => revAcc
    | tok :: rest =>
      let piece := renderTok firstWord tok
      let isDQ := isStraightDoubleQuote tok
      let isSQ := isStraightSingleQuote tok
      let addSpace :=
        if (isDQ && inDQuote) || (isSQ && inSQuote) then false
        else hasPrev && needsLeadingSpace prevOpen tok
      let revAcc' :=
        if addSpace then piece :: spaceClean :: revAcc
        else piece :: revAcc
      let nextFirst :=
        if isSentenceEndToken tok then true
        else match tok with
          | .punct _ => firstWord
          | _ => false
      let nextOpen :=
        if isDQ then !inDQuote
        else if isSQ then !inSQuote
        else match tok with
          | .punct p => isOpeningPunct p.chars
          | _ => false
      let nextInDQ := if isDQ then !inDQuote else inDQuote
      let nextInSQ := if isSQ then !inSQuote else inSQuote
      collect nextFirst true nextOpen nextInDQ nextInSQ revAcc' rest
  let revPieces := collect true false false false false [] (toks.filterMap normalizeToken)
  revPieces.foldl (fun acc x => CleanText.append x acc) CleanText.empty

end Title

def WorkTitle.renderSentenceCase (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (Title.joinTokens Title.renderTokenSentence wt.tokens)

def WorkTitle.renderTitleCase (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (Title.joinTokens Title.renderTokenTitleCase wt.tokens)

def WorkTitle.isEmpty (wt : WorkTitle) : Bool :=
  !Title.hasSubstantiveToken wt.tokens

def ContainerTitle.render (ct : ContainerTitle) : CleanText :=
  ct.text

end CampCite.Core
