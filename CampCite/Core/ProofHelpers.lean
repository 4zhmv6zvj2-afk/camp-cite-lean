import CampCite.Core.Contributor

namespace CampCite.Core

def cleanLit (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

def joinChars (parts : List String) : List Char :=
  parts.flatMap String.toList

def mkPerson (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

end CampCite.Core
