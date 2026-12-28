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

def capitalizeClean (t : CleanText) : CleanText :=
  match hList : t.chars with
  | [] => CleanText.empty
  | c :: cs =>
    ⟨asciiToUpper c :: cs.map asciiToLower, by
      have hClean : isCleanChars (c :: cs) = true := by
        have := t.clean
        rw [hList] at this
        exact this
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
      have hHead : (!isForbiddenControl (asciiToUpper c)) = true := by
        rw [asciiToUpper_preserves_clean c hClean.1]; rfl
      have hTail : isCleanChars (cs.map asciiToLower) = true :=
        map_preserves_clean asciiToLower asciiToLower_preserves_clean cs hClean.2
      simp only [isCleanChars, List.all_cons, hHead, Bool.true_and]
      exact hTail⟩

def isClosingOrAttachedPunct (cs : List Char) : Bool :=
  match cs with
  | [':'] | [','] | [';'] | ['.'] | ['?'] | ['!'] | [')'] | [']'] | ['\''] | ['-'] => true
  | _ => false

def isOpeningPunct (cs : List Char) : Bool :=
  match cs with
  | ['('] | ['['] | ['\''] => true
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

private def joinTokens (renderTok : Bool → TitleToken → CleanText)
    (toks : List TitleToken) : CleanText :=
  let rec go (firstWord : Bool) (hasPrev : Bool) (prevOpen : Bool)
      (acc : CleanText) : List TitleToken → CleanText
    | [] => acc
    | tok :: rest =>
      let piece := renderTok firstWord tok
      let sep := if hasPrev && needsLeadingSpace prevOpen tok then spaceClean else CleanText.empty
      let acc' := CleanText.append acc (CleanText.append sep piece)
      let nextFirst :=
        match tok with
        | .punct _ => firstWord
        | _ => false
      let nextOpen :=
        match tok with
        | .punct p => isOpeningPunct p.chars
        | _ => false
      go nextFirst true nextOpen acc' rest
  go true false false CleanText.empty toks

end Title

def WorkTitle.renderSentenceCase (wt : WorkTitle) : CleanText :=
  Title.joinTokens Title.renderTokenSentence wt.tokens

def WorkTitle.renderTitleCase (wt : WorkTitle) : CleanText :=
  Title.joinTokens Title.renderTokenTitleCase wt.tokens

def WorkTitle.isEmpty (wt : WorkTitle) : Bool :=
  wt.tokens.isEmpty

def ContainerTitle.render (ct : ContainerTitle) : CleanText :=
  ct.text

end CampCite.Core
