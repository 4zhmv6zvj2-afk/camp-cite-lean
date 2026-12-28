import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G20_Performances

namespace CampCite.CTR13.Proofs.G20Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def mkP (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2 }

private def mkPRole (sur ini role : String)
    (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide)
    (h3 : isCleanChars role.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2, role := .custom (c role h3) }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG20_1_bare : CTRRecord :=
  { id := c "g20_1_bare"
    ctrSection := .g20 .g20_1
    date := .published { year := 2024, month := some 6, day := some 7 }
    creators := [mkP "Vance" "L."]
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "tour")] }
    venue := some (c "Example Stadium, York") }

theorem g20_1_concert_bare_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G20.format true .g20_1 recG20_1_bare none)) =
      [ (.plain, ch ["Vance, L. (2024) "]),
        (.italic, ch ["Harbour tour"]),
        (.plain, ch [" [Example Stadium, York. 7 June]."]) ] := rfl

private def recG20_1_attr : CTRRecord :=
  { id := c "g20_1_attr"
    ctrSection := .g20 .g20_1
    creators := [mkP "Hale" "J."]
    date := .published { year := 2017 }
    title := { tokens := [.plainWord (c "North"), .plainWord (c "suite")] }
    description := some (c "Performed by Example Symphony Orchestra")
    venue := some (c "Civic Hall, Chester")
    eventDate := some (c "20 October") }

theorem g20_1_concert_attributed_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G20.format true .g20_1 recG20_1_attr none)) =
      [ (.plain, ch ["Hale, J. (2017) "]),
        (.italic, ch ["North suite"]),
        (.plain, ch [". Performed by Example Symphony Orchestra [Civic Hall, Chester. 20 October]."]) ] := rfl

private def recG20_2 : CTRRecord :=
  { id := c "g20_2_dance"
    ctrSection := .g20 .g20_2
    creators := [mkPRole "Bell" "F." "chor."]
    date := .published { year := 1962 }
    title := { tokens := [.plainWord (c "Autumn"), .plainWord (c "steps")] }
    description := some (c "Performed by Example Ballet")
    venue := some (c "Central Theatre, Leeds")
    eventDate := some (c "22 October 2024") }

theorem g20_2_dance_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G20.format true .g20_2 recG20_2 none)) =
      [ (.plain, ch ["Bell, F. (chor.) (1962) "]),
        (.italic, ch ["Autumn steps"]),
        (.plain, ch [". Performed by Example Ballet [Central Theatre, Leeds. 22 October 2024]."]) ] := rfl

private def recG20_3 : CTRRecord :=
  { id := c "g20_3_play"
    ctrSection := .g20 .g20_3
    creators := [mkP "Rowe" "W."]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "The"), .plainWord (c "clockmaker's"), .plainWord (c "garden")] }
    description := some (c "Performed by Example Stage Company. Directed by I. Grant")
    venue := some (c "Market Playhouse, Norwich")
    eventDate := some (c "26 February") }

theorem g20_3_play_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G20.format true .g20_3 recG20_3 none)) =
      [ (.plain, ch ["Rowe, W. (2022) "]),
        (.italic, ch ["The clockmaker's garden"]),
        (.plain, ch [". Performed by Example Stage Company. Directed by I. Grant [Market Playhouse, Norwich. 26 February]."]) ] := rfl

private def recG20_4 : CTRRecord :=
  { id := c "g20_4_musical"
    ctrSection := .g20 .g20_4
    creators := [mkP "Shaw" "T.", mkP "Nolan" "C."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Beacon"), .plainWord (c "street")] }
    description := some (c "Music by T. Shaw; choreography by C. Nolan.")
    venue := some (c "Lyric Stage, Cardiff")
    eventDate := some (c "4 May") }

theorem g20_4_musical_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G20.format true .g20_4 recG20_4 none)) =
      [ (.plain, ch ["Shaw, T. and Nolan, C. (2023) "]),
        (.italic, ch ["Beacon street"]),
        (.plain, ch [". Music by T. Shaw; choreography by C. Nolan. [Lyric Stage, Cardiff. 4 May]."]) ] := rfl

theorem g20_5_unsupported_returns_empty :
    (Sections.G20.format true .g20_5 recG20_1_bare none,
     Sections.G20.diagnose .g20_5 recG20_1_bare,
     Sections.G20.requireAccessedForDoi .g20_5) = ([], [], false) := rfl

end CampCite.CTR13.Proofs.G20Examples
