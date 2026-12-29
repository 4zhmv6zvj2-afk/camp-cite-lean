import CampCite.HarvardAU.Plan

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def exFilm : HarvardAURecord :=
  { id := c "ex_film", harvardSection := .unsw_film
    date := .published { year := 1979 }
    title := { tokens := [.plainWord (c "Southern"), .plainWord (c "Horizon")] }
    publisher := some (c "Harbour Films"), publisherPlace := some (c "Sydney") }

theorem unsw_ex_film_ref_and_intext_comma :
    let doc : HarvardAUDocument :=
      { records := [exFilm]
        clusters := [{ id := c "cl_f", mode := .parenthetical, items := [{ recordId := c "ex_film" }] }] }
    (renderReference exFilm none).plainChars =
      ch ["Southern Horizon, 1979, motion picture, Harbour Films, Sydney."] ∧
    ((planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Southern Horizon, 1979)"]) := ⟨rfl, rfl⟩

private def exTvProgram : HarvardAURecord :=
  { id := c "ex_tvp", harvardSection := .unsw_tv_program
    date := .published { year := 2023, month := some 8, day := some 14 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "Watch")] }
    publisher := some (c "ABC"), publisherPlace := some (c "Sydney") }

theorem unsw_ex_tv_program :
    (renderReference exTvProgram none).plainChars =
    ch ["Coastal Watch 2023, television program, ABC, Sydney, 14 August."] := rfl

private def exTvEpisode : HarvardAURecord :=
  { id := c "ex_tve", harvardSection := .unsw_tv_episode
    date := .published { year := 2023, month := some 9, day := some 4 }
    title := { tokens := [.plainWord (c "High"), .plainWord (c "Water")] }
    containerTitle := some { text := c "Tidewater Stories" }
    publisher := some (c "SBS"), publisherPlace := some (c "Melbourne") }

theorem unsw_ex_tv_episode_roman_quoted :
    let doc : HarvardAUDocument :=
      { records := [exTvEpisode]
        clusters := [{ id := c "cl_e", mode := .parenthetical, items := [{ recordId := c "ex_tve" }] }] }
    (renderReference exTvEpisode none).plainChars =
      ch ["High Water: Tidewater Stories 2023, television program, SBS, Melbourne, 4 September."] ∧
    ((planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["('High Water' 2023)"]) := ⟨rfl, rfl⟩

private def exOnlineVideo : HarvardAURecord :=
  { id := c "ex_vid", harvardSection := .unsw_online_video
    creators := [.organisation { name := c "Coastal Lab" }]
    date := .published { year := 2024, month := some 6, day := some 12 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "Tank"), .plainWord (c "Demo")] }
    containerTitle := some { text := c "YouTube" }
    url := some (NormalizedUrl.mkUrl "https://example.org/watch/wave-demo")
    accessedDate := some { year := 2025, month := some 1, day := some 20 } }

theorem unsw_ex_online_video :
    (renderReference exOnlineVideo none).plainChars =
    ch ["Coastal Lab 2024, Wave Tank Demo, online video, 12 June, ",
        "YouTube, accessed 20 January 2025, <https://example.org/watch/wave-demo>."] := by decide

private def exOnlineVideoPlace : HarvardAURecord :=
  { id := c "ex_vid_p", harvardSection := .unsw_online_video
    creators := [.organisation { name := c "Coastal Lab" }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Reef"), .plainWord (c "Survey")] }
    publisherPlace := some (c "Perth")
    url := some (NormalizedUrl.mkUrl "https://example.org/watch/reef-survey")
    accessedDate := some { year := 2024, month := some 3, day := some 4 } }

theorem unsw_ex_online_video_place_before_label :
    (renderReference exOnlineVideoPlace none).plainChars =
    ch ["Coastal Lab 2023, Reef Survey, Perth, online video, ",
        "accessed 4 March 2024, <https://example.org/watch/reef-survey>."] := by decide

private def exPodcast : HarvardAURecord :=
  { id := c "ex_pod", harvardSection := .unsw_podcast
    date := .published { year := 2024, month := some 10, day := some 3 }
    title := { tokens := [.plainWord (c "Ocean"), .plainWord (c "Voices")] }
    publisher := some (c "ABC Radio National")
    url := some (NormalizedUrl.mkUrl "https://example.org/podcasts/ocean-voices")
    accessedDate := some { year := 2025, month := some 2, day := some 5 } }

theorem unsw_ex_podcast :
    (renderReference exPodcast none).plainChars =
    ch ["Ocean Voices 2024, podcast radio programme, ABC Radio National, ",
        "3 October, accessed 5 February 2025, <https://example.org/podcasts/ocean-voices>."] := by decide

private def exConfUnpub : HarvardAURecord :=
  { id := c "ex_cu", harvardSection := .unsw_conference_unpublished
    creators := [p "Vargas" "L."]
    date := .published { year := 2024 }
    conferenceDate := some { year := 2024, month := some 5, day := some 12, endDay := some 14 }
    title := { tokens := [.plainWord (c "Mangrove"), .plainWord (c "Carbon"), .plainWord (c "Flux")] }
    conferenceName := some (c "Australasian Coastal Symposium")
    institution := some (c "University of Bayside")
    conferenceLocation := some (c "Sydney") }

theorem unsw_ex_conference_unpublished :
    (renderReference exConfUnpub none).plainChars =
    ch ["Vargas, L 2024, 'Mangrove carbon flux', paper presented at the ",
        "Australasian Coastal Symposium, University of Bayside, Sydney, 12-14 May."] := by decide

theorem unsw_ex_conference_unpublished_dedup_the :
    (renderReference { exConfUnpub with conferenceName := some (c "the Southern Marine Forum") } none).plainChars =
    ch ["Vargas, L 2024, 'Mangrove carbon flux', paper presented at the ",
        "Southern Marine Forum, University of Bayside, Sydney, 12-14 May."] := by decide

private def exAiTool : HarvardAURecord :=
  { id := c "ex_ait", harvardSection := .unsw_ai_tool
    creators := [.organisation { name := c "OpenAI" }]
    date := .published { year := 2025 }
    title := { tokens := [.properNoun (c "ChatGPT")] }
    url := some (NormalizedUrl.mkUrl "https://example.org/chatgpt")
    accessedDate := some { year := 2025, month := some 2, day := some 27 } }

theorem unsw_ex_ai_tool_feb_2025 :
    (renderReference exAiTool none).plainChars =
    ch ["OpenAI. 2025, ChatGPT [Large language model], ",
        "Retrieved February 27, 2025, from https://example.org/chatgpt."] := by decide

private def exAiChat : HarvardAURecord :=
  { id := c "ex_aic", harvardSection := .unsw_ai_chat
    creators := [.organisation { name := c "Anthropic" }]
    date := .published { year := 2025, month := some 2, day := some 20 }
    title := { tokens := [.plainWord (c "Summary"), .plainWord (c "of"), .plainWord (c "tidal"), .plainWord (c "equations")] }
    containerTitle := some { text := c "Claude" }
    version := some (c "3.7")
    url := some (NormalizedUrl.mkUrl "https://example.org/claude/chat/99")
    accessedDate := some { year := 2025, month := some 2, day := some 27 } }

theorem unsw_ex_ai_chat_feb_2025 :
    (renderReference exAiChat none).plainChars =
    ch ["Anthropic. 2025, 'Summary of tidal equations' [Generative AI chat], ",
        "Claude, version 3.7, 20 February, Retrieved February 27, 2025, ",
        "from https://example.org/claude/chat/99."] := by decide

theorem unsw_ex_tv_program_intext_full_date_and_episode_italics :
    let doc : HarvardAUDocument :=
      { records := [exTvProgram, exTvEpisode]
        clusters :=
          [{ id := c "cl_p", mode := .parenthetical, items := [{ recordId := c "ex_tvp" }] },
           { id := c "cl_e", mode := .parenthetical, items := [{ recordId := c "ex_tve" }] }] }
    renderReference exTvEpisode none =
      [ StyledText.italicRun (c "High Water"),
        StyledText.plainRun (c ": Tidewater Stories 2023, television program, SBS, Melbourne, 4 September.") ] ∧
    ((planDocument doc).renderedClusters.map (fun rc => rc.content.plainChars)) =
      [ ch ["(Coastal Watch 14 August 2023)"],
        ch ["('High Water' 2023)"] ] := by decide

private def exOnlineVideoTitleLed : HarvardAURecord :=
  { id := c "ex_vid_tl", harvardSection := .unsw_online_video
    date := .published { year := 1925 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "Lights")] }
    url := some (NormalizedUrl.mkUrl "https://example.org/watch/harbour-lights")
    accessedDate := some { year := 2024, month := some 6, day := some 20 } }

theorem unsw_ex_online_video_title_led_comma :
    renderReference exOnlineVideoTitleLed none =
      [ StyledText.italicRun (c "Harbour Lights"),
        StyledText.plainRun (c ", 1925, online video, accessed 20 June 2024, <https://example.org/watch/harbour-lights>.") ] := by decide

private def exNoDateWeb : HarvardAURecord :=
  { id := c "ex_nd", harvardSection := .unsw_webpage
    creators := [p "Sato" "M."]
    date := .noDate
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "lanterns")] }
    url := some (NormalizedUrl.mkUrl "https://example.org/lanterns")
    accessedDate := some { year := 2024, month := some 5, day := some 1 } }

private def exSameYearA : HarvardAURecord :=
  { id := c "ex_sy_a", harvardSection := .unsw_book
    creators := [p "Kerr" "G."]
    date := .published { year := 1972 }
    title := { tokens := [.plainWord (c "Alpha"), .plainWord (c "tides")] }
    publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") }

private def exSameYearB : HarvardAURecord :=
  { id := c "ex_sy_b", harvardSection := .unsw_book
    creators := [p "Kerr" "G."]
    date := .published { year := 1972 }
    title := { tokens := [.plainWord (c "Beta"), .plainWord (c "tides")] }
    publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") }

theorem unsw_ex_intext_nd_and_same_year_suffix_spacing :
    let doc : HarvardAUDocument :=
      { records := [exNoDateWeb, exSameYearA, exSameYearB]
        clusters :=
          [{ id := c "cl_nd", mode := .parenthetical, items := [{ recordId := c "ex_nd" }] },
           { id := c "cl_sy", mode := .narrative,
             items := [{ recordId := c "ex_sy_a" }, { recordId := c "ex_sy_b" }] }] }
    ((planDocument doc).renderedClusters.map (fun rc => rc.content.plainChars)) =
      [ ch ["(Sato n.d.)"],
        ch ["Kerr (1972a, 1972b)"] ] := by decide

end CampCite.HarvardAU.Proofs
