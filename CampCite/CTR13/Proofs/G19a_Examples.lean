import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G19a_Art_Images

namespace CampCite.CTR13.Proofs.G19aExamples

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

private def recG19_1a_venue : CTRRecord :=
  { id := c "g19_1a_venue"
    ctrSection := .g19 .g19_1a
    date := .published { year := 2022, endYear := some 2023 }
    title := { tokens := [.plainWord (c "Light"), .plainWord (c "and"), .plainWord (c "glass")] }
    venue := some (c "Example Art Hall, Leeds")
    eventDate := some (c "10 October 2022-4 March 2023") }

theorem g19_1a_venue_exhibition_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_1a recG19_1a_venue none)) =
      [ (.italic, ch ["Light and glass"]),
        (.plain, ch [" (2022–2023) [Exhibition]. Example Art Hall, Leeds. 10 October 2022-4 March 2023."]) ] := rfl

private def recG19_1a_online : CTRRecord :=
  { id := c "g19_1a_online"
    ctrSection := .g19 .g19_1a
    creators := [mkP "Solberg" "K."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Echo"), .plainWord (c "chambers")] }
    venue := some (c "Hall")
    eventDate := some (c "May")
    url := some (u "https://example.org/e1")
    accessedDate := some { year := 2025, month := some 6, day := some 3 } }

theorem g19_1a_online_exhibition_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_1a recG19_1a_online none)) =
      [ (.plain, ch ["Solberg, K. (2023) "]),
        (.italic, ch ["Echo chambers"]),
        (.plain, ch [" [Online exhibition]. Hall. May. Available at: https://example.org/e1 (Accessed: 3 June 2025)."]) ] := rfl

private def recG19_1b : CTRRecord :=
  { id := c "g19_1b_inst"
    ctrSection := .g19 .g19_1b
    creators := [mkP "Mercer" "L."]
    date := .published { year := 2018 }
    title := { tokens := [.plainWord (c "Glass"), .plainWord (c "corridor")] }
    venue := some (c "Civic Gallery, York")
    accessedDate := some { year := 2024, month := some 10, day := some 31 } }

theorem g19_1b_installation_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_1b recG19_1b none)) =
      [ (.plain, ch ["Mercer, L. (2018) "]),
        (.italic, ch ["Glass corridor"]),
        (.plain, ch [" [Installation]. Civic Gallery, York (Viewed: 31 October 2024)."]) ] := rfl

private def recG19_2 : CTRRecord :=
  { id := c "g19_2_art"
    ctrSection := .g19 .g19_2
    creators := [mkP "Ortega" "M."]
    date := .published { year := 1954 }
    title := { tokens := [.plainWord (c "Winter"), .plainWord (c "orchard")] }
    medium := some (c "Painting")
    venue := some (c "City Museum, Glasgow")
    accessedDate := some { year := 2024, month := some 2, day := some 21 } }

theorem g19_2_original_art_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_2 recG19_2 none)) =
      [ (.plain, ch ["Ortega, M. (1954) "]),
        (.italic, ch ["Winter orchard"]),
        (.plain, ch [" [Painting]. City Museum, Glasgow (Viewed: 21 February 2024)."]) ] := rfl

private def recG19_3 : CTRRecord :=
  { id := c "g19_3_online"
    ctrSection := .g19 .g19_3
    creators := [mkP "Ito" "R."]
    date := .published { year := 1971 }
    title := { tokens := [.plainWord (c "Copper"), .plainWord (c "horizon")] }
    medium := some (c "Oil on canvas")
    url := some (u "https://example.org/art/copper-horizon")
    accessedDate := some { year := 2025, month := some 6, day := some 9 } }

theorem g19_3_online_art_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_3 recG19_3 none)) =
      [ (.plain, ch ["Ito, R. (1971) "]),
        (.italic, ch ["Copper horizon"]),
        (.plain, ch [" [Oil on canvas]. Available at: https://example.org/art/copper-horizon (Accessed: 9 June 2025)."]) ] := rfl

private def recG19_4 : CTRRecord :=
  { id := c "g19_4_digital"
    ctrSection := .g19 .g19_4
    creators := [mkP "Varela" "T."]
    date := .published { year := 2023 }
    title := { tokens := [.properNoun (c "Slate"), .properNoun (c "Echo")] }
    url := some (u "https://example.org/digital/slate-echo")
    accessedDate := some { year := 2025, month := some 6, day := some 6 } }

theorem g19_4_digital_art_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19a.format true .g19_4 recG19_4 none)) =
      [ (.plain, ch ["Varela, T. (2023) "]),
        (.italic, ch ["Slate Echo"]),
        (.plain, ch [" [Digital art]. Available at: https://example.org/digital/slate-echo (Accessed: 6 June 2025)."]) ] := rfl

theorem g19a_sibling_returns_empty :
    Sections.G19a.format true .g19_6a recG19_4 none = [] := rfl

end CampCite.CTR13.Proofs.G19aExamples
