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
  deriving DecidableEq, Repr

namespace Locator

def renderInText : Locator → CleanText
  | .single p =>
    CleanText.append (CleanText.mkClean "p. ") (CleanText.ofNat p)
  | .numericRange s f =>
    CleanText.concat [CleanText.mkClean "pp. ", CleanText.ofNat s, enDashClean, CleanText.ofNat f]
  | .alphaRange s f =>
    CleanText.concat [CleanText.mkClean "pp. ", s, enDashClean, f]
  | .roman v =>
    if v.chars.contains (Char.ofNat 0x2013) || v.chars.contains '-' then
      CleanText.append (CleanText.mkClean "pp. ") v
    else
      CleanText.append (CleanText.mkClean "p. ") v
  | .list ps =>
    let joined := CleanText.intercalate (CleanText.mkClean ", ") ps
    if ps.length <= 1 then CleanText.append (CleanText.mkClean "p. ") joined
    else CleanText.append (CleanText.mkClean "pp. ") joined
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

def renderInRef : Locator → CleanText
  | .articleNumber num =>
    CleanText.append (CleanText.mkClean "article ") num
  | loc => renderInText loc

end Locator

end CampCite.Core
