import CampCite.APA7.Plan

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def pw (s : String) (h : isCleanChars s.toList = true := by decide) : TitleToken :=
  .plainWord (CleanText.mkClean s h)

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def pRole (sur init roleLbl : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide)
    (hr : isCleanChars roleLbl.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs
            initials := CleanText.mkClean init hi
            role := .custom (CleanText.mkClean roleLbl hr) }

private def recReview : APARecord :=
  { id := c "rev1", apaSection := .ch10_7_review
    creators := [p "Haddad" "M."]
    date := .published { year := 2024 }
    title := { tokens := [pw "Charting", pw "new", pw "waters"] }
    genre := some (c "Review of the book Coastal systems, by A. Reed")
    containerTitle := some { text := c "Marine Quarterly" }
    volume := some (c "19"), issue := some (c "1")
    locator := some (.numericRange 88 90) }

theorem apa_10_7_review_example :
    (renderReference recReview none).plainChars =
    ch ["Haddad, M. (2024). Charting new waters [Review of the book Coastal systems, by A. Reed]. ",
        "Marine Quarterly, 19(1), 88–90."] := by decide

private def recPreprint : APARecord :=
  { id := c "pre1", apaSection := .ch10_8_preprint
    creators := [p "Cho" "E."]
    date := .published { year := 2024 }
    title := { tokens := [pw "Fast", pw "spectral", pw "wave", pw "solvers"] }
    arxivId := some (c "arXiv:2405.01234") }

theorem apa_10_8_preprint_example :
    (renderReference recPreprint none).plainChars =
    ch ["Cho, E. (2024). Fast spectral wave solvers. arXiv. https://arxiv.org/abs/2405.01234"] := by decide

theorem apa_10_8_preprint_empty_arxiv_prefix_omits_url :
    (renderReference { recPreprint with arxivId := some (c "arXiv:") } none).plainChars =
    ch ["Cho, E. (2024). Fast spectral wave solvers."] := by decide

private def recManuscript : APARecord :=
  { id := c "ms1", apaSection := .ch10_8_manuscript
    creators := [p "Gomez" "R."]
    date := .published { year := 2023 }
    title := { tokens := [pw "Intertidal", pw "mapping", pw "notes"] }
    institution := some (c "Department of Ocean Studies, Northbridge University") }

theorem apa_10_8_manuscript_example :
    (renderReference recManuscript none).plainChars =
    ch ["Gomez, R. (2023). Intertidal mapping notes [Unpublished manuscript]. ",
        "Department of Ocean Studies, Northbridge University."] := by decide

private def recDataset : APARecord :=
  { id := c "ds1", apaSection := .ch10_9_dataset
    creators := [p "Meyer" "D."]
    date := .published { year := 2023 }
    title := { tokens := [pw "North", pw "bay", pw "buoy", pw "readings"] }
    archiveId := some (c "ICPSR 36966")
    version := some (c "V1")
    publisher := some (c "Coastal Data Consortium")
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.data.36966") }

theorem apa_10_9_dataset_example :
    (renderReference recDataset none).plainChars =
    ch ["Meyer, D. (2023). North bay buoy readings (ICPSR 36966; Version V1) [Data set]. ",
        "Coastal Data Consortium. https://doi.org/10.5555/example.data.36966"] := by decide

private def recSoftware : APARecord :=
  { id := c "sw1", apaSection := .ch10_10_software
    creators := [.organisation { name := c "Northbridge Analytics" }]
    date := .published { year := 2024 }
    title := { tokens := [pw "WaveSim", pw "Pro"] }
    version := some (c "29")
    publisher := some (c "Northbridge Analytics")
    url := some (NormalizedUrl.mkUrl "https://example.org/wavesim") }

theorem apa_10_10_software_example :
    (renderReference recSoftware none).plainChars =
    ch ["Northbridge Analytics. (2024). WaveSim Pro (Version 29) [Computer software]. ",
        "https://example.org/wavesim"] := by decide

private def recApp : APARecord :=
  { id := c "app1", apaSection := .ch10_10_app
    creators := [.organisation { name := c "Harbour Labs" }]
    date := .published { year := 2024 }
    title := { tokens := [pw "TideWatch"] }
    version := some (c "3.2")
    publisher := some (c "App Store")
    url := some (NormalizedUrl.mkUrl "https://example.org/tidewatch") }

theorem apa_10_10_app_example :
    (renderReference recApp none).plainChars =
    ch ["Harbour Labs. (2024). TideWatch (Version 3.2) [Mobile app]. App Store. ",
        "https://example.org/tidewatch"] := by decide

private def recAiChat : APARecord :=
  { id := c "aic1", apaSection := .ch10_10_ai_chat
    creators := [.organisation { name := c "ExampleAI" }]
    date := .published { year := 2025, month := some 3, day := some 14 }
    title := { tokens := [pw "Summary", pw "of", pw "Qualitative", pw "Coding", pw "Themes"] }
    containerTitle := some { text := c "ExampleModel 4" }
    url := some (NormalizedUrl.mkUrl "https://example.org/share/chat-42") }

theorem apa_10_10_ai_chat_example :
    (renderReference recAiChat none).plainChars =
    ch ["ExampleAI. (2025, March 14). Summary of qualitative coding themes [Generative AI chat]. ",
        "ExampleModel 4. https://example.org/share/chat-42"] := by decide

private def recAiTool : APARecord :=
  { id := c "ait1", apaSection := .ch10_10_ai_tool
    creators := [.organisation { name := c "ExampleAI" }]
    date := .published { year := 2025 }
    title := { tokens := [pw "ExampleGPT"] }
    publisher := some (c "ExampleAI")
    url := some (NormalizedUrl.mkUrl "https://example.org/chat") }

theorem apa_10_10_ai_tool_example :
    (renderReference recAiTool none).plainChars =
    ch ["ExampleAI. (2025). ExampleGPT [Large language model]. https://example.org/chat"] := by decide

private def recFilm : APARecord :=
  { id := c "f1", apaSection := .ch10_12_film
    otherContributors := [pRole "Park" "J.-H." "director"]
    date := .published { year := 2019 }
    title := { tokens := [pw "Harbour", pw "lights"] }
    translatedTitle := some (c "Port lanterns")
    publisher := some (c "Northbridge Studios") }

theorem apa_10_12_film_example :
    (renderReference recFilm none).plainChars =
    ch ["Park, J.-H. (Director). (2019). Harbour lights [Port lanterns] [Film]. ",
        "Northbridge Studios."] := by decide

private def recTvEpisode : APARecord :=
  { id := c "tv1", apaSection := .ch10_12_tv_episode
    otherContributors :=
      [pRole "Mercer" "J." "writer", pRole "Kerr" "D." "director",
       pRole "Vance" "L." "executive_producer"]
    date := .published { year := 2023, month := some 11, day := some 12 }
    title := { tokens := [pw "Chapter", pw "1", .punct (c ":"), pw "The", pw "Crossing"] }
    partLabel := some (c "Season 1, Episode 1")
    containerTitle := some { text := c "Tidewater" }
    publisher := some (c "Beacon Television") }

theorem apa_10_12_tv_episode_example :
    (renderReference recTvEpisode none).plainChars =
    ch ["Mercer, J. (Writer), & Kerr, D. (Director). (2023, November 12). ",
        "Chapter 1: The crossing (Season 1, Episode 1) [TV series episode]. ",
        "In L. Vance (Executive Producer), Tidewater. Beacon Television."] := by decide

private def recMusicAlbum : APARecord :=
  { id := c "alb1", apaSection := .ch10_13_music
    creators := [p "Haddad" "M."]
    date := .published { year := 2022 }
    title := { tokens := [pw "Tidal", pw "Sketches"] }
    publisher := some (c "Harbour Records")
    url := some (NormalizedUrl.mkUrl "https://example.org/music/tidal-sketches") }

theorem apa_10_13_music_album_example :
    (renderReference recMusicAlbum none).plainChars =
    ch ["Haddad, M. (2022). Tidal sketches [Album]. Harbour Records. ",
        "https://example.org/music/tidal-sketches"] := by decide

private def recMusicSong : APARecord :=
  { id := c "sng1", apaSection := .ch10_13_music
    creators := [p "Haddad" "M."]
    date := .published { year := 2024 }
    title := { tokens := [pw "Evening", pw "Bell"] }
    containerTitle := some { text := c "Harbour Nights" }
    publisher := some (c "Bay Label") }

theorem apa_10_13_music_song_example :
    (renderReference recMusicSong none).plainChars =
    ch ["Haddad, M. (2024). Evening bell [Song]. On Harbour nights. Bay Label."] := by decide

private def recMusicRerecorded : APARecord :=
  { id := c "sng_r", apaSection := .ch10_13_music
    creators := [p "Vance" "L."]
    date := .published { year := 2023 }
    originalDate := some { year := 1968 }
    title := { tokens := [pw "Northern", pw "Wind"] }
    descriptors := [c "Recorded by Coastal Choir"]
    containerTitle := some { text := c "Collected Hymns" }
    publisher := some (c "Northbridge Records") }

theorem apa_10_13_music_rerecorded_example :
    (renderReference recMusicRerecorded none).plainChars =
    ch ["Vance, L. (2023). Northern wind [Recorded by Coastal Choir] [Song]. ",
        "On Collected hymns. Northbridge Records. (Original work recorded 1968)"] := by decide

private def recPodcast : APARecord :=
  { id := c "pod1", apaSection := .ch10_13_podcast
    otherContributors := [pRole "Rao" "S." "host"]
    date := .published { year := 2020, endYear := some 2024 }
    title := { tokens := [pw "Deep", pw "currents"] }
    publisher := some (c "Public Radio Network")
    url := some (NormalizedUrl.mkUrl "https://example.org/podcasts/deep-currents") }

theorem apa_10_13_podcast_example :
    (renderReference recPodcast none).plainChars =
    ch ["Rao, S. (Host). (2020–2024). Deep currents [Audio podcast]. ",
        "Public Radio Network. https://example.org/podcasts/deep-currents"] := by decide

private def recPodcastEp : APARecord :=
  { id := c "pep1", apaSection := .ch10_13_podcast_episode
    otherContributors := [pRole "Rao" "S." "host"]
    date := .published { year := 2024, month := some 5, day := some 14 }
    title := { tokens := [pw "Estuary", pw "echoes"] }
    partLabel := some (c "No. 443")
    containerTitle := some { text := c "Deep currents" }
    publisher := some (c "Public Radio Network")
    url := some (NormalizedUrl.mkUrl "https://example.org/podcasts/443") }

theorem apa_10_13_podcast_episode_example :
    (renderReference recPodcastEp none).plainChars =
    ch ["Rao, S. (Host). (2024, May 14). Estuary echoes (No. 443) [Audio podcast episode]. ",
        "In Deep currents. Public Radio Network. https://example.org/podcasts/443"] := by decide

private def recVideo : APARecord :=
  { id := c "vid1", apaSection := .ch10_14_video
    creators := [.organisation { name := c "Coastal Lab" }]
    handle := some (c "coastallab")
    date := .published { year := 2023, month := some 6, day := some 5 }
    title := { tokens := [pw "How", pw "cities", pw "adapt", pw "to", pw "tides"] }
    containerTitle := some { text := c "YouTube" }
    url := some (NormalizedUrl.mkUrl "https://example.org/watch?v=123") }

theorem apa_10_14_video_example :
    (renderReference recVideo none).plainChars =
    ch ["Coastal Lab [@coastallab]. (2023, June 5). How cities adapt to tides [Video]. ",
        "YouTube. https://example.org/watch?v=123"] := by decide

private def recSocial : APARecord :=
  { id := c "soc1", apaSection := .ch10_15_social
    creators := [.organisation { name := c "Coastal Observatory" }]
    handle := some (c "@CoastalObs")
    date := .published { year := 2024, month := some 5, day := some 14 }
    title := { tokens := [pw "Wave", pw "update", pw "🌊", pw "#OceanData"] }
    descriptors := [c "Image attached"]
    genre := some (c "Post")
    containerTitle := some { text := c "X" }
    url := some (NormalizedUrl.mkUrl "https://example.org/CoastalObs/status/1") }

theorem apa_10_15_social_example :
    renderReference recSocial none =
    [ StyledText.plainRun (c "Coastal Observatory [@CoastalObs]. (2024, May 14). "),
      StyledText.italicRun (c "Wave update "),
      StyledText.plainRun (c "🌊"),
      StyledText.italicRun (c " #OceanData"),
      StyledText.plainRun (c " [Image attached] [Post]. X. https://example.org/CoastalObs/status/1") ] := by decide

private def recWebpage : APARecord :=
  { id := c "web1", apaSection := .ch10_16_webpage
    date := .published { year := 2024, month := some 4, day := some 10 }
    title := { tokens := [pw "Annual", pw "shoreline", pw "guidance"] }
    publisher := some (c "Coastal Observatory")
    url := some (NormalizedUrl.mkUrl "https://example.org/guidance") }

theorem apa_10_16_webpage_example :
    (renderReference recWebpage none).plainChars =
    ch ["Coastal Observatory. (2024, April 10). Annual shoreline guidance. ",
        "https://example.org/guidance"] := by decide

private def recOther : APARecord :=
  { id := c "oth1", apaSection := .ch09_other
    creators := [p "Bauer" "K."]
    date := .published { year := 2024 }
    title := { tokens := [pw "Field", pw "calibration", pw "sheet"] }
    genre := some (c "Technical note")
    publisher := some (c "Harbour Institute") }

theorem apa_09_other_example :
    (renderReference recOther none).plainChars =
    ch ["Bauer, K. (2024). Field calibration sheet [Technical note]. Harbour Institute."] := by decide

theorem apa_09_other_fallback_warning :
    (Audit.diagnoseRecord recOther).any
      (fun d => d.code == ct "GENERIC_FALLBACK_USED" && d.severity == .warning) = true ∧
    (Audit.diagnoseRecord recWebpage).any
      (fun d => d.code == ct "GENERIC_FALLBACK_USED") = false := ⟨by decide, by decide⟩

theorem apa_10_15_social_em_dash_truncation_example :
    (Ch10_SocialWeb.truncateWordsClean 20
      (c "w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17—w18 w19 w20 w21 w22")).chars =
    ch ["w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17—w18 w19 w20"] := by decide

theorem apa_10_15_social_em_dash_boundary_cut_example :
    (Ch10_SocialWeb.truncateWordsClean 20
      (c "w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20—w21")).chars =
    ch ["w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20"] := by decide

private def recSocialRedditHandle : APARecord :=
  { id := c "soc_rd", apaSection := .ch10_15_social
    creators := [p "Ortega" "M."]
    handle := some (c "harbour_mod")
    date := .published { year := 2024, month := some 4, day := some 2 }
    title := { tokens := [pw "Harbour", pw "sensor", pw "notes"] }
    genre := some (c "Online forum post")
    containerTitle := some { text := c "Reddit" }
    url := some (NormalizedUrl.mkUrl "https://example.org/r/harbour/1") }

theorem apa_10_15_social_reddit_plain_handle_example :
    (renderReference recSocialRedditHandle none).plainChars =
    ch ["Ortega, M. [harbour_mod]. (2024, April 2). Harbour sensor notes ",
        "[Online forum post]. Reddit. https://example.org/r/harbour/1"] := by decide

private def recWebEmDashLower : APARecord :=
  { id := c "web_el", apaSection := .ch10_16_webpage
    creators := [.organisation { name := c "Coastal Lab" }]
    date := .published { year := 2025, month := some 1, day := some 8 }
    title := { tokens := [.properNoun (c "SolventX"), .punct (c "—"), pw "aqueous", pw "solution"] }
    genre := some (c "Reference sheet")
    containerTitle := some { text := c "Lab Index" }
    url := some (NormalizedUrl.mkUrl "https://example.org/sheets/solventx") }

private def recWebEmDashUpper : APARecord :=
  { id := c "web_eu", apaSection := .ch10_16_webpage
    creators := [.organisation { name := c "Coastal Lab" }]
    date := .published { year := 2025, month := some 1, day := some 9 }
    title := { tokens := [pw "Retraction", .punct (c "—"), pw "Methods", pw "overview"] }
    containerTitle := some { text := c "Lab Index" }
    url := some (NormalizedUrl.mkUrl "https://example.org/sheets/retraction") }

theorem apa_10_16_webpage_em_dash_preserves_leading_case :
    (renderReference recWebEmDashLower none).plainChars =
      ch ["Coastal Lab. (2025, January 8). SolventX—aqueous solution [Reference sheet]. ",
          "Lab Index. https://example.org/sheets/solventx"] ∧
    (renderReference recWebEmDashUpper none).plainChars =
      ch ["Coastal Lab. (2025, January 9). Retraction—Methods overview. ",
          "Lab Index. https://example.org/sheets/retraction"] := by decide

private def recSocialOpeningQuote : APARecord :=
  { id := c "soc_q", apaSection := .ch10_15_social
    creators := [.organisation { name := c "Bay Museum" }]
    handle := some (c "@baymuseum")
    date := .published { year := 2024, month := some 12, day := some 3 }
    title := { tokens := [
      pw "“See", pw "our", pw "new", pw "map", pw "of", pw "red", pw "oak",
      pw "bay", pw "and", pw "old", pw "sea", pw "log", pw "for", pw "all",
      pw "who", pw "row", pw "by", pw "the", pw "low", pw "bar",
      pw "at", pw "dawn”" ] }
    genre := some (c "Photo")
    containerTitle := some { text := c "Instagram" }
    url := some (NormalizedUrl.mkUrl "https://example.org/p/1") }

theorem apa_10_15_social_truncation_preserves_opening_quotes :
    (Ch10_SocialWeb.truncateWordsClean 20
      (c "“w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21”")).chars =
      ch ["“w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20"] ∧
    (Ch10_SocialWeb.truncateWordsClean 20
      (c "\"w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21\"")).chars =
      ch ["\"w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20"] := ⟨by decide, by decide⟩

theorem apa_10_15_social_format_preserves_opening_quote :
    renderReference recSocialOpeningQuote none =
      [ StyledText.plainRun (c "Bay Museum [@baymuseum]. (2024, December 3). "),
        StyledText.italicRun (c "“See our new map of red oak bay and old sea log for all who row by the low bar"),
        StyledText.plainRun (c " [Photo]. Instagram. https://example.org/p/1") ] := by decide

private def recTvSeriesMulti : APARecord :=
  { id := c "tvs_m", apaSection := .ch10_12_film
    otherContributors :=
      [pRole "Mercer" "J." "executive_producer",
       pRole "Kerr" "D." "executive_producer",
       pRole "Vance" "L." "executive_producer"]
    date := .published { year := 2019, endYear := some 2023 }
    title := { tokens := [pw "Northern", pw "Tide"] }
    genre := some (c "TV series")
    publisher := some (c "Beacon Television; Harbour Pictures") }

private def recTvSeriesSingle : APARecord :=
  { id := c "tvs_s", apaSection := .ch10_12_film
    otherContributors := [pRole "Mercer" "J." "executive_producer"]
    date := .published { year := 2022 }
    title := { tokens := [pw "Winter", pw "Crossing"] }
    genre := some (c "TV series")
    publisher := some (c "Beacon Television") }

theorem apa_10_12_tv_series_multi_producers :
    let doc : APADocument :=
      { records := [recTvSeriesMulti, recTvSeriesSingle]
        clusters :=
          [{ id := c "cl_par", mode := .parenthetical, items := [{ recordId := c "tvs_m" }] },
           { id := c "cl_nar", mode := .narrative, items := [{ recordId := c "tvs_m" }] },
           { id := c "cl_sng", mode := .parenthetical, items := [{ recordId := c "tvs_s" }] }] }
    (renderReference recTvSeriesMulti none).plainChars =
      ch ["Mercer, J., Kerr, D., & Vance, L. (Executive Producers). (2019–2023). ",
          "Northern tide [TV series]. Beacon Television; Harbour Pictures."] ∧
    (renderReference recTvSeriesSingle none).plainChars =
      ch ["Mercer, J. (Executive Producer). (2022). Winter crossing [TV series]. Beacon Television."] ∧
    ((planDocument doc).renderedClusters.map (fun rc => rc.content.plainChars)) =
      [ ch ["(Mercer et al., 2019–2023)"],
        ch ["Mercer et al. (2019–2023)"],
        ch ["(Mercer, 2022)"] ] := by decide

end CampCite.APA7.Proofs
