import CampCite.Core.CleanText

namespace CampCite.Core

def enDashClean : CleanText :=
  CleanText.mkClean "–"

inductive Locator where
  | single (page : Nat)
  | numericRange (start finish : Nat)
  | alphaRange (start finish : CleanText)
  | roman (val : CleanText)
  | list (pages : List CleanText)
  | articleNumber (num : CleanText)
  | para (start : Nat) (finish : Option Nat)
  | statute (pinpoint : CleanText)
  | timestamp (ts : CleanText)
  | actSceneLine (act scene line : CleanText)
  | custom (text : CleanText)
  deriving DecidableEq, Repr

namespace Locator

private def normalizeHyphenChar (c : Char) : Char :=
  if c == '-' then Char.ofNat 0x2013 else c

private theorem normalizeHyphenChar_clean (c : Char) (hc : isForbiddenControl c = false) :
    isForbiddenControl (normalizeHyphenChar c) = false := by
  unfold normalizeHyphenChar
  by_cases h : c == '-'
  . simp only [h, ↓reduceIte]; rfl
  . simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hc

private theorem normalizeHyphens_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map normalizeHyphenChar) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨normalizeHyphenChar_clean c h.1, ih h.2⟩

private def normalizeHyphens (t : CleanText) : CleanText :=
  ⟨t.chars.map normalizeHyphenChar, normalizeHyphens_clean t.chars t.clean⟩

def isValid : Locator → Bool
  | .single p => p >= 1
  | .numericRange s f => s >= 1 && s <= f
  | .alphaRange s f => !CleanText.isBlank s && !CleanText.isBlank f
  | .roman v => !CleanText.isBlank v
  | .list ps => !ps.isEmpty && ps.all (fun p => !CleanText.isBlank p)
  | .articleNumber num => !CleanText.isBlank num
  | .para s none => s >= 1
  | .para s (some f) => s >= 1 && s <= f
  | .statute pin => !CleanText.isBlank pin
  | .timestamp ts => !CleanText.isBlank ts
  | .actSceneLine act scene line =>
    !CleanText.isBlank act && !CleanText.isBlank scene && !CleanText.isBlank line
  | .custom text => !CleanText.isBlank text

def renderInText : Locator → CleanText
  | .single p =>
    CleanText.append (CleanText.mkClean "p. ") (CleanText.ofNat p)
  | .numericRange s f =>
    CleanText.concat [CleanText.mkClean "pp. ", CleanText.ofNat s, enDashClean, CleanText.ofNat f]
  | .alphaRange s f =>
    CleanText.concat [CleanText.mkClean "pp. ", s, enDashClean, f]
  | .roman v =>
    let vn := normalizeHyphens v
    if vn.chars.contains (Char.ofNat 0x2013) then
      CleanText.append (CleanText.mkClean "pp. ") vn
    else
      CleanText.append (CleanText.mkClean "p. ") vn
  | .list ps =>
    let psNorm := ps.map normalizeHyphens
    let joined := CleanText.intercalate (CleanText.mkClean ", ") psNorm
    let isPlural :=
      psNorm.length > 1 ||
      psNorm.any (fun p => p.chars.contains (Char.ofNat 0x2013))
    if isPlural then CleanText.append (CleanText.mkClean "pp. ") joined
    else CleanText.append (CleanText.mkClean "p. ") joined
  | .articleNumber num =>
    CleanText.append (CleanText.mkClean "article ") num
  | .para s none =>
    CleanText.append (CleanText.mkClean "para. ") (CleanText.ofNat s)
  | .para s (some f) =>
    CleanText.concat [CleanText.mkClean "paras. ", CleanText.ofNat s, enDashClean, CleanText.ofNat f]
  | .statute pin => pin
  | .timestamp ts => ts
  | .actSceneLine act scene line =>
    CleanText.concat [act, CleanText.mkClean ".", scene, CleanText.mkClean ": ", line]
  | .custom text => text

def renderInRef : Locator → CleanText
  | .articleNumber num =>
    CleanText.append (CleanText.mkClean "article ") num
  | loc => renderInText loc

end Locator

end CampCite.Core
