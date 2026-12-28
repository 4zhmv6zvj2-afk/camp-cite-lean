import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G22b_OnlineVideo_Broadcast

namespace CampCite.CTR13.Proofs.G22bExamples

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

private def recG22_3d : CTRRecord :=
  { id := c "g22_3d_comm"
    ctrSection := .g22 .g22_3d
    creators := [mkP "Nkosi" "T."]
    date := .published { year := 2001 }
    containerTitle := some { text := c "Granite harbour" }
    editors := [mkP "Nkosi" "T."]
    medium := some (c "DVD")
    publisher := some (c "Meridian Home Media") }

theorem g22_3d_commentary_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_3d recG22_3d none)) =
      [ (.plain, ch ["Nkosi, T. (2001) 'Director's commentary', "]),
        (.italic, ch ["Granite harbour"]),
        (.plain, ch [". Directed by T. Nkosi [DVD]. Meridian Home Media."]) ] := rfl

private def recG22_3e : CTRRecord :=
  { id := c "g22_3e_int"
    ctrSection := .g22 .g22_3e
    creators := [mkP "Nkosi" "T."]
    date := .published { year := 2001 }
    editors := [mkP "Patel" "R."]
    containerTitle := some { text := c "Granite harbour" }
    medium := some (c "DVD")
    publisher := some (c "Meridian Home Media") }

theorem g22_3e_interview_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_3e recG22_3e none)) =
      [ (.plain, ch ["Nkosi, T. (2001) Interviewed by R. Patel. "]),
        (.italic, ch ["Granite harbour"]),
        (.plain, ch [" [DVD]. Meridian Home Media."]) ] := rfl

private def recG22_4 : CTRRecord :=
  { id := c "g22_4_vid"
    ctrSection := .g22 .g22_4
    creators := [.organisation { name := c "Civic Forum" }]
    date := .published { year := 2024, month := some 5, day := some 18 }
    title := wt [.plainWord (c "Designing"), .plainWord (c "quiet"), .plainWord (c "streets")]
    url := some (u "https://example.org/videos/quiet-streets")
    accessedDate := some { year := 2025, month := some 1, day := some 10 } }

theorem g22_4_online_video_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_4 recG22_4 none)) =
      [ (.plain, ch ["Civic Forum (2024) "]),
        (.italic, ch ["Designing quiet streets"]),
        (.plain, ch [". 18 May. Available at: https://example.org/videos/quiet-streets (Accessed: 10 January 2025)."]) ] := rfl

private def recG22_5 : CTRRecord :=
  { id := c "g22_5_pres"
    ctrSection := .g22 .g22_5
    creators := [.organisation { name := c "Northbridge Labs" }]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Modular"), .plainWord (c "sensor"), .plainWord (c "networks")]
    formatTag := some (c "Slide deck")
    url := some (u "https://example.org/slides/sensors")
    accessedDate := some { year := 2025, month := some 2, day := some 1 } }

theorem g22_5_online_presentation_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_5 recG22_5 none)) =
      [ (.plain, ch ["Northbridge Labs (2024) "]),
        (.italic, ch ["Modular sensor networks"]),
        (.plain, ch [" [Slide deck]. Available at: https://example.org/slides/sensors (Accessed: 1 February 2025)."]) ] := rfl

private def recG22_6 : CTRRecord :=
  { id := c "g22_6_vod"
    ctrSection := .g22 .g22_6
    creators := [mkP "Chen" "L."]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Guide"), .plainWord (c "to"), .plainWord (c "field"), .plainWord (c "notes")]
    url := some (u "https://example.org/vodcasts/field-notes")
    accessedDate := some { year := 2025, month := some 3, day := some 12 } }

theorem g22_6_vodcast_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_6 recG22_6 none)) =
      [ (.plain, ch ["Chen, L. (2024) "]),
        (.italic, ch ["Guide to field notes"]),
        (.plain, ch [" [Vodcast]. Available at: https://example.org/vodcasts/field-notes (Accessed: 12 March 2025)."]) ] := rfl

private def recG22_7 : CTRRecord :=
  { id := c "g22_7_scr"
    ctrSection := .g22 .g22_7
    creators := [mkP "Al-Mansoor" "N."]
    date := .published { year := 2023 }
    title := wt [.plainWord (c "Configuring"), .plainWord (c "the"), .plainWord (c "import"), .plainWord (c "plugin")]
    url := some (u "https://example.org/screencasts/import-plugin")
    accessedDate := some { year := 2025, month := some 3, day := some 14 } }

theorem g22_7_screencast_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22b.format true .g22_7 recG22_7 none)) =
      [ (.plain, ch ["Al-Mansoor, N. (2023) "]),
        (.italic, ch ["Configuring the import plugin"]),
        (.plain, ch [" [Screencast]. Available at: https://example.org/screencasts/import-plugin (Accessed: 14 March 2025)."]) ] := rfl

theorem g22b_sibling_returns_empty :
    Sections.G22b.format true .g22_1a recG22_4 none = [] := rfl

end CampCite.CTR13.Proofs.G22bExamples
