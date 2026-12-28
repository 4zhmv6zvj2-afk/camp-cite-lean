import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G23_Software_Games

namespace CampCite.CTR13.Proofs.G23Examples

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

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG23_1 : CTRRecord :=
  { id := c "g23_1_game"
    ctrSection := .g23 .g23_1
    creators := [.organisation { name := c "Alder Interactive" }]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Signal"), .plainWord (c "tower")]
    publisher := some (c "Harbour Games")
    url := some (u "https://example.org/games/signal-tower")
    accessedDate := some { year := 2025, month := some 4, day := some 3 } }

theorem g23_1_video_game_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G23.format true .g23_1 recG23_1 none)) =
      [ (.plain, ch ["Alder Interactive (2024) "]),
        (.italic, ch ["Signal tower"]),
        (.plain, ch [" [Video game]. Harbour Games. ",
                     "Available at: https://example.org/games/signal-tower ",
                     "(Accessed: 3 April 2025)."]) ] := by decide

private def recG23_2 : CTRRecord :=
  { id := c "g23_2_soft"
    ctrSection := .g23 .g23_2
    creators := [.organisation { name := c "Tidewater Tools" }]
    date := .published { year := 2023 }
    title := wt [.plainWord (c "grid"), .plainWord (c "mapper"), .plainWord (c "for"), .plainWord (c "surveys")]
    edition := some (c "Version 4.2.0")
    url := some (u "https://example.org/software/grid-mapper")
    accessedDate := some { year := 2025, month := some 4, day := some 5 } }

theorem g23_2_software_title_case_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G23.format true .g23_2 recG23_2 none)) =
      [ (.plain, ch ["Tidewater Tools (2023) "]),
        (.italic, ch ["Grid Mapper for Surveys"]),
        (.plain, ch [" (Version 4.2.0) [Computer program]. ",
                     "Available at: https://example.org/software/grid-mapper ",
                     "(Accessed: 5 April 2025)."]) ] := by decide

private def recG23_3 : CTRRecord :=
  { id := c "g23_3_app"
    ctrSection := .g23 .g23_3
    creators := [mkP "Lindqvist" "A.", mkP "Patel" "R."]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "tide"), .plainWord (c "pocket")]
    edition := some (c "Version 2.1")
    url := some (u "https://example.org/apps/tide-pocket")
    accessedDate := some { year := 2025, month := some 4, day := some 6 } }

theorem g23_3_mobile_app_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G23.format true .g23_3 recG23_3 none)) =
      [ (.plain, ch ["Lindqvist, A. and Patel, R. (2024) "]),
        (.italic, ch ["Tide Pocket"]),
        (.plain, ch [" (Version 2.1) [Mobile app]. ",
                     "Available at: https://example.org/apps/tide-pocket ",
                     "(Accessed: 6 April 2025)."]) ] := by decide

end CampCite.CTR13.Proofs.G23Examples
