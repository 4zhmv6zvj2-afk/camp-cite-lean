import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G22a_Films_TV

namespace CampCite.CTR13.Proofs.G22aExamples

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

private def recG22_1a : CTRRecord :=
  { id := c "g22_1a_prog"
    ctrSection := .g22 .g22_1a
    date := .published { year := 2023, month := some 9, day := some 12 }
    title := wt [.plainWord (c "Tidal"), .plainWord (c "estuaries"), .plainWord (c "explained")]
    publisher := some (c "Channel North")
    eventDate := some (c "20:00") }

theorem g22_1a_programme_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1a recG22_1a none)) =
      [ (.italic, ch ["Tidal estuaries explained"]),
        (.plain, ch [" (2023) Channel North, 12 September, 20:00."]) ] := rfl

private def recG22_1a_presenter : CTRRecord :=
  { id := c "g22_1a_pres"
    ctrSection := .g22 .g22_1a
    creators := [mkP "Kowalski" "M."]
    date := .published { year := 2024, month := some 3, day := some 5 }
    title := wt [.plainWord (c "Coastal"), .plainWord (c "survey")]
    publisher := some (c "Civic Television")
    eventDate := some (c "21:30") }

theorem g22_1a_presenter_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1a recG22_1a_presenter none)) =
      [ (.plain, ch ["Kowalski, M. (2024) "]),
        (.italic, ch ["Coastal survey"]),
        (.plain, ch [". Civic Television, 5 March, 21:30."]) ] := rfl

private def recG22_1b : CTRRecord :=
  { id := c "g22_1b_ep"
    ctrSection := .g22 .g22_1b
    date := .published { year := 2024, month := some 4, day := some 11 }
    title := wt [.plainWord (c "Harbour"), .plainWord (c "lights")]
    containerTitle := some { text := c "Port Watch" }
    series := some (c "season 4")
    issue := some (c "episode 7")
    publisher := some (c "Channel East")
    eventDate := some (c "19:30") }

theorem g22_1b_episode_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1b recG22_1b none)) =
      [ (.plain, ch ["'Harbour lights' (2024) "]),
        (.italic, ch ["Port Watch"]),
        (.plain, ch [", season 4, episode 7. Channel East. 11 April, 19:30."]) ] := rfl

private def recG22_1b_whole : CTRRecord :=
  { id := c "g22_1b_whole"
    ctrSection := .g22 .g22_1b
    date := .published { year := 2019, endYear := some 2023 }
    title := wt [.plainWord (c "Beacon"), .plainWord (c "ridge")]
    formatTag := some (c "TV series")
    publisher := some (c "Channel West") }

theorem g22_1b_whole_series_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1b recG22_1b_whole none)) =
      [ (.italic, ch ["Beacon ridge"]),
        (.plain, ch [" (2019–2023) [TV series]. Channel West."]) ] := rfl

private def recG22_1c : CTRRecord :=
  { id := c "g22_1c_dvd"
    ctrSection := .g22 .g22_1c
    date := .published { year := 2022 }
    title := wt [.plainWord (c "North"), .plainWord (c "sea"), .plainWord (c "series"),
      .plainWord (c "1"), .plainWord (c "and"), .plainWord (c "2")]
    reprintNote := some (c "First broadcast 2020–2021")
    medium := some (c "DVD")
    publisher := some (c "Alder Home Video") }

theorem g22_1c_dvd_boxset_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1c recG22_1c none)) =
      [ (.italic, ch ["North sea series 1 and 2"]),
        (.plain, ch [" (2022). First broadcast 2020–2021 [DVD]. Alder Home Video."]) ] := rfl

private def recG22_1d : CTRRecord :=
  { id := c "g22_1d_ep_dvd"
    ctrSection := .g22 .g22_1d
    date := .published { year := 2022 }
    title := wt [.plainWord (c "Storm"), .plainWord (c "gate")]
    containerTitle := some { text := c "North Sea series 2" }
    medium := some (c "DVD")
    publisher := some (c "Alder Home Video") }

theorem g22_1d_dvd_episode_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_1d recG22_1d none)) =
      [ (.plain, ch ["'Storm gate' (2022) "]),
        (.italic, ch ["North Sea series 2"]),
        (.plain, ch [" [DVD]. Alder Home Video."]) ] := rfl

private def recG22_2a : CTRRecord :=
  { id := c "g22_2a_stream"
    ctrSection := .g22 .g22_2a
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Saltmarsh")]
    series := some (c "series 1")
    publisher := some (c "Fenland Films")
    collectionName := some (c "StreamGrid")
    accessedDate := some { year := 2025, month := some 2, day := some 8 } }

theorem g22_2a_streamed_programme_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_2a recG22_2a none)) =
      [ (.italic, ch ["Saltmarsh"]),
        (.plain, ch [" (2024) series 1. Fenland Films. Available at: StreamGrid (Accessed: 8 February 2025)."]) ] := rfl

private def recG22_2b_num : CTRRecord :=
  { id := c "g22_2b_num"
    ctrSection := .g22 .g22_2b
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Outer"), .plainWord (c "channel")]
    containerTitle := some { text := c "Saltmarsh" }
    series := some (c "series 1")
    issue := some (c "episode 3")
    publisher := some (c "Fenland Films")
    collectionName := some (c "StreamGrid")
    accessedDate := some { year := 2025, month := some 2, day := some 8 } }

theorem g22_2b_streamed_episode_numbered_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_2b recG22_2b_num none)) =
      [ (.plain, ch ["'Outer channel' (2024) "]),
        (.italic, ch ["Saltmarsh"]),
        (.plain, ch [", series 1, episode 3. Fenland Films. Available at: StreamGrid (Accessed: 8 February 2025)."]) ] := rfl

private def recG22_2b_date : CTRRecord :=
  { id := c "g22_2b_date"
    ctrSection := .g22 .g22_2b
    date := .published { year := 2024, month := some 6, day := some 14 }
    title := wt [.plainWord (c "Rural"), .plainWord (c "bridges")]
    containerTitle := some { text := c "Island Almanac" }
    venue := some (c "Channel North")
    collectionName := some (c "Broadcast Archive")
    accessedDate := some { year := 2025, month := some 2, day := some 9 } }

theorem g22_2b_streamed_episode_dated_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_2b recG22_2b_date none)) =
      [ (.plain, ch ["'Rural bridges' (2024) "]),
        (.italic, ch ["Island Almanac"]),
        (.plain, ch [", Channel North, 14 June. Available at: Broadcast Archive (Accessed: 9 February 2025)."]) ] := rfl

private def recG22_3a : CTRRecord :=
  { id := c "g22_3a_cinema"
    ctrSection := .g22 .g22_3a
    date := .published { year := 2023 }
    title := wt [.plainWord (c "Breakwater")]
    editors := [mkP "Sato" "K."]
    publisher := some (c "Harbour Pictures") }

theorem g22_3a_cinema_film_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_3a recG22_3a none)) =
      [ (.italic, ch ["Breakwater"]),
        (.plain, ch [" (2023) Directed by K. Sato. [Feature film]. Harbour Pictures."]) ] := rfl

private def recG22_3b : CTRRecord :=
  { id := c "g22_3b_stream"
    ctrSection := .g22 .g22_3b
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Winter"), .plainWord (c "anchorage")]
    editors := [mkP "Diaz" "P."]
    collectionName := some (c "CinemaCloud")
    accessedDate := some { year := 2025, month := some 1, day := some 22 } }

theorem g22_3b_streamed_film_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_3b recG22_3b none)) =
      [ (.italic, ch ["Winter anchorage"]),
        (.plain, ch [" (2024) Directed by P. Diaz. Available at: CinemaCloud (Accessed: 22 January 2025)."]) ] := rfl

private def recG22_3c_dvd : CTRRecord :=
  { id := c "g22_3c_dvd"
    ctrSection := .g22 .g22_3c
    date := .published { year := 1999 }
    title := wt [.plainWord (c "Granite"), .plainWord (c "harbour")]
    editors := [mkP "Nkosi" "T."]
    medium := some (c "DVD")
    publisher := some (c "Meridian Home Media") }

theorem g22_3c_dvd_film_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_3c recG22_3c_dvd none)) =
      [ (.italic, ch ["Granite harbour"]),
        (.plain, ch [" (1999) Directed by T. Nkosi [DVD]. Meridian Home Media."]) ] := rfl

private def recG22_3c_reissue : CTRRecord :=
  { id := c "g22_3c_reissue"
    ctrSection := .g22 .g22_3c
    date := .published { year := 1974 }
    title := wt [.plainWord (c "Low"), .plainWord (c "fog")]
    editors := [mkP "Vance" "E."]
    medium := some (c "DVD")
    identifier := some (c "CAT104")
    reprintNote := some (c "Reissued. Civic Film Archive, 2012.") }

theorem g22_3c_reissued_film_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G22a.format true .g22_3c recG22_3c_reissue none)) =
      [ (.italic, ch ["Low fog"]),
        (.plain, ch [" (1974) Directed by E. Vance. [DVD, CAT104]. Reissued. Civic Film Archive, 2012."]) ] := rfl

theorem g22a_sibling_returns_empty :
    Sections.G22a.format true .g22_4 recG22_1a none = [] := rfl

end CampCite.CTR13.Proofs.G22aExamples
