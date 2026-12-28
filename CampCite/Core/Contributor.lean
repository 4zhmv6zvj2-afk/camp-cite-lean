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
  particle : Option CleanText := none
  role : ContributorRole := .author
  deriving DecidableEq, Repr

structure Organisation where
  name : CleanText
  shortName : Option CleanText := none
  deriving DecidableEq, Repr

inductive Contributor where
  | person (p : Person)
  | organisation (o : Organisation)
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

private def collapseSpaces (prevSpace : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == ' ' then
      if prevSpace then collapseSpaces true cs
      else ' ' :: collapseSpaces true cs
    else
      c :: collapseSpaces false cs

private def trimSpaces (cs : List Char) : List Char :=
  let noLead := cs.dropWhile (fun c => c == ' ')
  (noLead.reverse.dropWhile (fun c => c == ' ')).reverse

def foldSortChars (cs : List Char) : List Char :=
  trimSpaces (collapseSpaces false (cs.map foldSortChar))

def foldSortText (s : String) : String :=
  String.ofList (foldSortChars s.toList)

/-- Strip leading English articles (`a `, `an `, `the `) for CTR Section F title collation. -/
def foldTitleSortChars (cs : List Char) : List Char :=
  let base := foldSortChars cs
  if listHasPrefix base ['t', 'h', 'e', ' '] then base.drop 4
  else if listHasPrefix base ['a', 'n', ' '] then base.drop 3
  else if listHasPrefix base ['a', ' '] then base.drop 2
  else base

def contributorSortKey : Contributor → List Char
  | .person p =>
    -- CTR 13th Section F: demote surname particle after surname/initials when stored separately.
    let base := foldSortChars p.surname.chars ++ [',', ' '] ++ foldSortChars p.initials.chars
    match p.particle with
    | none => base
    | some part => base ++ [' '] ++ foldSortChars part.chars
  | .organisation o =>
    foldTitleSortChars o.name.chars

def personRefName (p : Person) : CleanText :=
  let commaSpace := CleanText.mkClean ", "
  let space := CleanText.mkClean " "
  let base :=
    if p.initials.isEmpty then p.surname
    else CleanText.append p.surname (CleanText.append commaSpace p.initials)
  match p.particle with
  | none => base
  | some part =>
    if part.isEmpty then base
    else CleanText.append base (CleanText.append space part)

/-- CTR 13th G1.6/G1.7: editors after `in` appear initials-first (`Initials Surname`). -/
def personInitialsFirst (p : Person) : CleanText :=
  let space := CleanText.mkClean " "
  let withPart :=
    match p.particle with
    | none => p.surname
    | some part =>
      if part.isEmpty then p.surname
      else CleanText.append part (CleanText.append space p.surname)
  if p.initials.isEmpty then withPart
  else CleanText.append p.initials (CleanText.append space withPart)

def personInTextName (withInitials : Bool) (p : Person) : CleanText :=
  if withInitials && !p.initials.isEmpty then
    CleanText.append p.initials (CleanText.append (CleanText.mkClean " ") p.surname)
  else
    p.surname

def contributorInTextName (withInitials : Bool) : Contributor → CleanText
  | .person p => personInTextName withInitials p
  | .organisation o => o.name

def contributorRefName : Contributor → CleanText
  | .person p => personRefName p
  | .organisation o => o.name

def isPersonalAuthor : Contributor → Bool
  | .person _ => true
  | .organisation _ => false

end CampCite.Core
