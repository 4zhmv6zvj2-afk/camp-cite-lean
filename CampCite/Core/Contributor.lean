import CampCite.Core.CleanText

namespace CampCite.Core

inductive ContributorRole where
  | author
  | editor
  | translator
  | compiler
  | illustrator
  | narrator
  | custom (label : CleanText)
  deriving DecidableEq, Repr

structure Person where
  surname : CleanText
  initials : CleanText
  givenName : Option CleanText := none
  particle : Option CleanText := none
  suffix : Option CleanText := none
  role : ContributorRole := .author
  isStaticOrder : Bool := false
  isMononym : Bool := false
  deriving DecidableEq, Repr

structure Organisation where
  name : CleanText
  shortName : Option CleanText := none
  parentName : Option CleanText := none
  deriving DecidableEq, Repr

inductive Contributor where
  | person (p : Person)
  | organisation (o : Organisation)
  deriving DecidableEq, Repr

structure ContributorSortKey where
  primary : List Char
  secondary : List Char
  tertiary : List Char
  deriving DecidableEq, Repr

/-- Pure-Lean case and Latin-1 / Latin-Extended-A diacritic folding on NFC input. -/
def foldSortChar (c : Char) : Char :=
  let n := c.toNat
  if 65 <= n && n <= 90 then Char.ofNat (n + 32)
  else
    match n with
    | 0xC0 | 0xC1 | 0xC2 | 0xC3 | 0xC4 | 0xC5
    | 0xE0 | 0xE1 | 0xE2 | 0xE3 | 0xE4 | 0xE5 => 'a'
    | 0xC7 | 0xE7 => 'c'
    | 0xC8 | 0xC9 | 0xCA | 0xCB
    | 0xE8 | 0xE9 | 0xEA | 0xEB => 'e'
    | 0xCC | 0xCD | 0xCE | 0xCF
    | 0xEC | 0xED | 0xEE | 0xEF => 'i'
    | 0xD0 | 0xF0 => 'd'
    | 0xD1 | 0xF1 => 'n'
    | 0xD2 | 0xD3 | 0xD4 | 0xD5 | 0xD6 | 0xD8
    | 0xF2 | 0xF3 | 0xF4 | 0xF5 | 0xF6 | 0xF8 => 'o'
    | 0xD9 | 0xDA | 0xDB | 0xDC
    | 0xF9 | 0xFA | 0xFB | 0xFC => 'u'
    | 0xDD | 0xFD | 0xFF => 'y'
    | 0x100 | 0x101 | 0x102 | 0x103 | 0x104 | 0x105 => 'a'
    | 0x106 | 0x107 | 0x108 | 0x109 | 0x10A | 0x10B | 0x10C | 0x10D => 'c'
    | 0x10E | 0x10F | 0x110 | 0x111 => 'd'
    | 0x112 | 0x113 | 0x114 | 0x115 | 0x116 | 0x117 | 0x118 | 0x119 | 0x11A | 0x11B => 'e'
    | 0x11C | 0x11D | 0x11E | 0x11F | 0x120 | 0x121 | 0x122 | 0x123 => 'g'
    | 0x124 | 0x125 | 0x126 | 0x127 => 'h'
    | 0x128 | 0x129 | 0x12A | 0x12B | 0x12C | 0x12D | 0x12E | 0x12F | 0x130 | 0x131 => 'i'
    | 0x134 | 0x135 => 'j'
    | 0x136 | 0x137 => 'k'
    | 0x139 | 0x13A | 0x13B | 0x13C | 0x13D | 0x13E | 0x141 | 0x142 => 'l'
    | 0x143 | 0x144 | 0x145 | 0x146 | 0x147 | 0x148 => 'n'
    | 0x14C | 0x14D | 0x14E | 0x14F | 0x150 | 0x151 => 'o'
    | 0x154 | 0x155 | 0x156 | 0x157 | 0x158 | 0x159 => 'r'
    | 0x15A | 0x15B | 0x15C | 0x15D | 0x15E | 0x15F | 0x160 | 0x161 => 's'
    | 0x162 | 0x163 | 0x164 | 0x165 | 0x166 | 0x167 => 't'
    | 0x168 | 0x169 | 0x16A | 0x16B | 0x16C | 0x16D | 0x16E | 0x16F | 0x170 | 0x171 | 0x172 | 0x173 => 'u'
    | 0x174 | 0x175 => 'w'
    | 0x176 | 0x177 | 0x178 => 'y'
    | 0x179 | 0x17A | 0x17B | 0x17C | 0x17D | 0x17E => 'z'
    | _ => c

private def foldNormAux (seenNonSpace pendingSpace : Bool) (acc : List Char) :
    List Char → List Char
  | [] => acc.reverse
  | c :: cs =>
    if isUnicodeWhitespace c then
      foldNormAux seenNonSpace seenNonSpace acc cs
    else
      match c.toNat with
      | 0x22 | 0x27 | 0x2018 | 0x2019 | 0x201C | 0x201D | 0x2D | 0x2010 | 0x2013 =>
        foldNormAux seenNonSpace pendingSpace acc cs
      | 0xDF | 0x1E9E =>
        let acc' := if pendingSpace then 's' :: 's' :: ' ' :: acc else 's' :: 's' :: acc
        foldNormAux true false acc' cs
      | 0xC6 | 0xE6 =>
        let acc' := if pendingSpace then 'e' :: 'a' :: ' ' :: acc else 'e' :: 'a' :: acc
        foldNormAux true false acc' cs
      | 0x152 | 0x153 =>
        let acc' := if pendingSpace then 'e' :: 'o' :: ' ' :: acc else 'e' :: 'o' :: acc
        foldNormAux true false acc' cs
      | 0xDE | 0xFE =>
        let acc' := if pendingSpace then 'h' :: 't' :: ' ' :: acc else 'h' :: 't' :: acc
        foldNormAux true false acc' cs
      | 0x132 | 0x133 =>
        let acc' := if pendingSpace then 'j' :: 'i' :: ' ' :: acc else 'j' :: 'i' :: acc
        foldNormAux true false acc' cs
      | 0xFB00 =>
        let acc' := if pendingSpace then 'f' :: 'f' :: ' ' :: acc else 'f' :: 'f' :: acc
        foldNormAux true false acc' cs
      | 0xFB01 =>
        let acc' := if pendingSpace then 'i' :: 'f' :: ' ' :: acc else 'i' :: 'f' :: acc
        foldNormAux true false acc' cs
      | 0xFB02 =>
        let acc' := if pendingSpace then 'l' :: 'f' :: ' ' :: acc else 'l' :: 'f' :: acc
        foldNormAux true false acc' cs
      | 0xFB03 =>
        let acc' := if pendingSpace then 'i' :: 'f' :: 'f' :: ' ' :: acc else 'i' :: 'f' :: 'f' :: acc
        foldNormAux true false acc' cs
      | 0xFB04 =>
        let acc' := if pendingSpace then 'l' :: 'f' :: 'f' :: ' ' :: acc else 'l' :: 'f' :: 'f' :: acc
        foldNormAux true false acc' cs
      | _ =>
        let fc := foldSortChar c
        let acc' := if pendingSpace then fc :: ' ' :: acc else fc :: acc
        foldNormAux true false acc' cs

def foldSortChars (cs : List Char) : List Char :=
  foldNormAux false false [] cs

/-- Strip leading English articles (`a `, `an `, `the `) for CTR Section F title collation. -/
def foldTitleSortChars (cs : List Char) : List Char :=
  let base := foldSortChars cs
  if listHasPrefix base ['t', 'h', 'e', ' '] then base.drop 4
  else if listHasPrefix base ['a', 'n', ' '] then base.drop 3
  else if listHasPrefix base ['a', ' '] then base.drop 2
  else base

/-- Structural contributor sort key (primary surname, secondary initials, tertiary particle). -/
def contributorSortKey : Contributor → ContributorSortKey
  | .person p =>
    let partKey := match p.particle with
      | none => []
      | some part => foldSortChars part.chars
    { primary := foldSortChars p.surname.chars
      secondary := foldSortChars p.initials.chars
      tertiary := partKey }
  | .organisation o =>
    { primary := foldTitleSortChars o.name.chars
      secondary := []
      tertiary := [] }

/-- Surname-only structural key for co-authors / in-text sorting where initials are omitted. -/
def contributorInTextSortKey (withInitials : Bool) : Contributor → ContributorSortKey
  | .person p =>
    let partKey := match p.particle with
      | none => []
      | some part => foldSortChars part.chars
    { primary := foldSortChars p.surname.chars
      secondary := if withInitials then foldSortChars p.initials.chars else []
      tertiary := partKey }
  | .organisation o =>
    { primary := foldTitleSortChars o.name.chars
      secondary := []
      tertiary := [] }

def personRefName (p : Person) : CleanText :=
  let commaSpace := CleanText.mkClean ", "
  let space := CleanText.mkClean " "
  let base :=
    if CleanText.isBlank p.surname then
      if CleanText.isBlank p.initials then CleanText.empty else p.initials
    else if CleanText.isBlank p.initials then p.surname
    else CleanText.append p.surname (CleanText.append commaSpace p.initials)
  let withPart :=
    match p.particle with
    | none => base
    | some part =>
      if CleanText.isBlank part then base
      else if CleanText.isBlank base then part
      else CleanText.append base (CleanText.append space part)
  match p.suffix with
  | none => withPart
  | some suf =>
    if CleanText.isBlank suf then withPart
    else if CleanText.isBlank withPart then suf
    else CleanText.append withPart (CleanText.append commaSpace suf)

/-- CTR 13th G1.6/G1.7: editors after `in` appear initials-first (`Initials Surname`). -/
def personInitialsFirst (p : Person) : CleanText :=
  let space := CleanText.mkClean " "
  let commaSpace := CleanText.mkClean ", "
  let withPart :=
    match p.particle with
    | none => p.surname
    | some part =>
      if CleanText.isBlank part then p.surname
      else if CleanText.isBlank p.surname then part
      else CleanText.append part (CleanText.append space p.surname)
  let base :=
    if CleanText.isBlank p.initials then withPart
    else if CleanText.isBlank withPart then p.initials
    else CleanText.append p.initials (CleanText.append space withPart)
  match p.suffix with
  | none => base
  | some suf =>
    if CleanText.isBlank suf then base
    else if CleanText.isBlank base then suf
    else CleanText.append base (CleanText.append commaSpace suf)

/-- CTR 13th G1.8 / Section E: demoted `particle` and generational `suffix` appear in References and are omitted in-text; non-dropping particles belong in `surname`. -/
def personInTextName (withInitials : Bool) (p : Person) : CleanText :=
  if CleanText.isBlank p.surname then CleanText.empty
  else if withInitials && !CleanText.isBlank p.initials then
    CleanText.append p.initials (CleanText.append (CleanText.mkClean " ") p.surname)
  else
    p.surname

def contributorInTextName (withInitials : Bool) : Contributor → CleanText
  | .person p => personInTextName withInitials p
  | .organisation o => if CleanText.isBlank o.name then CleanText.empty else o.name

def personStaticOrderName (p : Person)
    (suffixSep : CleanText := CleanText.mkClean ", ") : CleanText :=
  let base :=
    if p.initials.isEmpty then p.surname
    else if p.surname.isEmpty then p.initials
    else CleanText.concat [p.surname, CleanText.mkClean " ", p.initials]
  match p.suffix with
  | none => base
  | some suf => CleanText.concat [base, suffixSep, suf]

def contributorRefName : Contributor → CleanText
  | .person p => personRefName p
  | .organisation o => if CleanText.isBlank o.name then CleanText.empty else o.name

end CampCite.Core
