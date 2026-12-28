import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G25_Public_Comms

namespace CampCite.CTR13.Proofs.G25Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def mkP (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2 }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG25_1 : CTRRecord :=
  { id := c "g25_1_msg"
    ctrSection := .g25 .g25_1
    creators := [mkP "Chen" "L."]
    date := .published { year := 2024, month := some 6, day := some 9 }
    title := wt [.plainWord (c "Notes"), .plainWord (c "on"), .plainWord (c "archive"), .plainWord (c "indexing")]
    containerTitle := some { text := c "Regional Archivists discussion list" }
    identifier := some (c "arch-list@example.org") }

theorem g25_1_discussion_message_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G25.format true .g25_1 recG25_1 none)) =
      [ (.plain, ch ["Chen, L. (2024) 'Notes on archive indexing', "]),
        (.italic, ch ["Regional Archivists discussion list"]),
        (.plain, ch [", 9 June. Available email: arch-list@example.org."]) ] := rfl

private def recG25_2 : CTRRecord :=
  { id := c "g25_2_list"
    ctrSection := .g25 .g25_2
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Coastal"), .plainWord (c "sensors"), .plainWord (c "list")]
    identifier := some (c "sensors@example.org")
    accessedDate := some { year := 2025, month := some 4, day := some 10 } }

theorem g25_2_discussion_group_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G25.format true .g25_2 recG25_2 none)) =
      [ (.italic, ch ["Coastal sensors list"]),
        (.plain, ch [" (2024). Available email: sensors@example.org (Accessed: 10 April 2025)."]) ] := rfl

private def recG25_3 : CTRRecord :=
  { id := c "g25_3_leaflet"
    ctrSection := .g25 .g25_3
    creators := [.organisation { name := c "River Trust" }]
    date := .noDate
    title := wt [.plainWord (c "Protect"), .plainWord (c "our"), .plainWord (c "estuary")]
    eventDate := some (c "12 June 2025") }

theorem g25_3_leaflet_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G25.format true .g25_3 recG25_3 none)) =
      [ (.plain, ch ["River Trust (no date) "]),
        (.italic, ch ["Protect our estuary"]),
        (.plain, ch [" [Leaflet]. 12 June 2025."]) ] := rfl

theorem g25_4_unsupported_empty :
    Sections.G25.format true .g25_4 recG25_1 none = [] := rfl

theorem g25_5_unsupported_empty :
    Sections.G25.format true .g25_5 recG25_1 none = [] := rfl

end CampCite.CTR13.Proofs.G25Examples
