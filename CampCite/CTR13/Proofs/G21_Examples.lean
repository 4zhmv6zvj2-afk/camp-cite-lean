import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G21_Audio

namespace CampCite.CTR13.Proofs.G21Examples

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

private def recG21_1_live : CTRRecord :=
  { id := c "g21_1_live"
    ctrSection := .g21 .g21_1
    date := .published { year := 2024, month := some 5, day := some 20 }
    title := { tokens := [.plainWord (c "Morning"), .plainWord (c "briefing")] }
    publisher := some (c "Example Radio One")
    eventDate := some (c "06:00") }

theorem g21_1_radio_live_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_1 recG21_1_live none)) =
      [ (.italic, ch ["Morning briefing"]),
        (.plain, ch [" (2024) Example Radio One, 20 May, 06:00."]) ] := rfl

private def recG21_2 : CTRRecord :=
  { id := c "g21_2_pod"
    ctrSection := .g21 .g21_2
    creators := [mkP "Garver" "J."]
    date := .published { year := 2023, month := some 6, day := some 5 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "notes"), .punct (c ":"),
      .plainWord (c "episode"), .plainWord (c "4")] }
    url := some (u "https://example.org/podcasts/harbour-4")
    accessedDate := some { year := 2025, month := some 5, day := some 25 } }

theorem g21_2_podcast_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_2 recG21_2 none)) =
      [ (.plain, ch ["Garver, J. (2023) "]),
        (.italic, ch ["Harbour notes: episode 4"]),
        (.plain, ch [" [Podcast]. 5 June. Available at: https://example.org/podcasts/harbour-4 (Accessed: 25 May 2025)."]) ] := rfl

private def recG21_3_track : CTRRecord :=
  { id := c "g21_3_track"
    ctrSection := .g21 .g21_3
    creators := [mkP "Cline" "T."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Silver"), .plainWord (c "lantern")] }
    containerTitle := some { text := c "North wind sessions" }
    collectionName := some (c "ExampleStream")
    accessedDate := some { year := 2025, month := some 8, day := some 14 } }

theorem g21_3_streaming_track_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_3 recG21_3_track none)) =
      [ (.plain, ch ["Cline, T. (2023) 'Silver lantern', "]),
        (.italic, ch ["North wind sessions"]),
        (.plain, ch [". Available at: ExampleStream (Accessed: 14 August 2025)."]) ] := rfl

private def recG21_3_album : CTRRecord :=
  { id := c "g21_3_album"
    ctrSection := .g21 .g21_3
    creators := [mkP "Cline" "T."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "North"), .plainWord (c "wind"), .plainWord (c "sessions")] }
    collectionName := some (c "ExampleStream")
    accessedDate := some { year := 2025, month := some 8, day := some 14 } }

theorem g21_3_streaming_album_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_3 recG21_3_album none)) =
      [ (.plain, ch ["Cline, T. (2023) "]),
        (.italic, ch ["North wind sessions"]),
        (.plain, ch [". Available at: ExampleStream (Accessed: 14 August 2025)."]) ] := rfl

private def recG21_4 : CTRRecord :=
  { id := c "g21_4_cd"
    ctrSection := .g21 .g21_4
    creators := [mkP "Bram" "M."]
    date := .published { year := 2004 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "rain")] }
    containerTitle := some { text := c "Quiet tides" }
    formatTag := some (c "CD")
    publisher := some (c "Example Records") }

theorem g21_4_cd_track_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_4 recG21_4 none)) =
      [ (.plain, ch ["Bram, M. (2004) 'Harbour rain', "]),
        (.italic, ch ["Quiet tides"]),
        (.plain, ch [" [CD]. Example Records."]) ] := rfl

private def recG21_5 : CTRRecord :=
  { id := c "g21_5_score"
    ctrSection := .g21 .g21_5
    creators := [mkP "Doyle" "F."]
    date := .published { year := 1999 }
    title := { tokens := [.plainWord (c "The"), .properNoun (c "Solent"), .plainWord (c "overture")] }
    medium := some (c "Musical score")
    description := some (c "Edited from composer's notes by J. Arden")
    publisher := some (c "Example Music Publishing") }

theorem g21_5_score_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_5 recG21_5 none)) =
      [ (.plain, ch ["Doyle, F. (1999) "]),
        (.italic, ch ["The Solent overture"]),
        (.plain, ch [" [Musical score]. Edited from composer's notes by J. Arden. Example Music Publishing."]) ] := rfl

private def recG21_6 : CTRRecord :=
  { id := c "g21_6_lyrics"
    ctrSection := .g21 .g21_6
    creators := [mkP "Ellis" "J.", mkP "Hart" "P."]
    date := .published { year := 1972 }
    title := { tokens := [.plainWord (c "Paper"), .plainWord (c "station")] }
    publisher := some (c "Example Songs Ltd") }

theorem g21_6_lyrics_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_6 recG21_6 none)) =
      [ (.plain, ch ["Ellis, J. and Hart, P. (1972) "]),
        (.italic, ch ["Paper station"]),
        (.plain, ch [". Example Songs Ltd."]) ] := rfl

private def recG21_7 : CTRRecord :=
  { id := c "g21_7_liner"
    ctrSection := .g21 .g21_7
    creators := [mkP "Quinn" "A."]
    date := .published { year := 1997 }
    title := { tokens := [.plainWord (c "Notes"), .plainWord (c "from"), .plainWord (c "studio"),
      .plainWord (c "two")] }
    containerTitle := some { text := c "Anthology of northern brass" }
    formatTag := some (c "CD liner notes")
    publisher := some (c "Example Audio") }

theorem g21_7_liner_notes_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G21.format true .g21_7 recG21_7 none)) =
      [ (.plain, ch ["Quinn, A. (1997) 'Notes from studio two'. In "]),
        (.italic, ch ["Anthology of northern brass"]),
        (.plain, ch [" [CD liner notes]. Example Audio."]) ] := rfl

end CampCite.CTR13.Proofs.G21Examples
