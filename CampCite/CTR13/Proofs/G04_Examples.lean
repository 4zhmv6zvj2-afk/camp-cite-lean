import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G04_Theses

namespace CampCite.CTR13.Proofs.G04Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def mkP (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2 }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

-- G4 Unpublished print thesis
private def recG4_print : CTRRecord :=
  { id := c "g4_print"
    ctrSection := .g04
    creators := [mkP "Hussain" "Z."]
    date := .published { year := 2021 }
    title := { tokens := [.plainWord (c "Sediment"), .plainWord (c "flows"), .plainWord (c "in"),
      .plainWord (c "tidal"), .plainWord (c "basins")] }
    description := some (c "Unpublished PhD thesis")
    publisher := some (c "University of Northbridge") }

theorem g4_print_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G04.format true recG4_print none)) =
      [ (.plain, ch ["Hussain, Z. (2021) "]),
        (.italic, ch ["Sediment flows in tidal basins"]),
        (.plain, ch [". Unpublished PhD thesis. University of Northbridge."]) ] := rfl

-- G4 Online repository thesis
private def recG4_online : CTRRecord :=
  { id := c "g4_online"
    ctrSection := .g04
    creators := [mkP "Novak" "E."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Urban"), .plainWord (c "canopy"), .plainWord (c "models")] }
    description := some (c "PhD thesis")
    publisher := some (c "Westford Univ")
    url := some (u "https://example.org/t24")
    accessedDate := some { year := 2025, month := some 3, day := some 1 } }

theorem g4_online_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G04.format true recG4_online none)) =
      [ (.plain, ch ["Novak, E. (2024) "]),
        (.italic, ch ["Urban canopy models"]),
        (.plain, ch [". PhD thesis. Westford Univ. Available at: https://example.org/t24 (Accessed: 1 March 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G04Examples
