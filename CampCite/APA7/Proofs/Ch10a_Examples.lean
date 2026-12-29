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

private def pn (s : String) (h : isCleanChars s.toList = true := by decide) : TitleToken :=
  .properNoun (CleanText.mkClean s h)

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def recJournal : APARecord :=
  { id := c "j1", apaSection := .ch10_1_journal
    creators := [p "Patel" "R. K.", p "Chen" "L."]
    date := .published { year := 2024 }
    title := { tokens := [pw "Coastal", pw "Models", .punct (c ":"), pw "A", pw "Review"] }
    containerTitle := some { text := c "Journal of Marine Science" }
    volume := some (c "14"), issue := some (c "2")
    locator := some (.numericRange 45 62)
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jms.2024.45") }

theorem apa_10_1_journal_example :
    (renderReference recJournal none).plainChars =
    ch ["Patel, R. K., & Chen, L. (2024). Coastal models: A review. ",
        "Journal of Marine Science, 14(2), 45–62. ",
        "https://doi.org/10.5555/example.jms.2024.45"] := by decide

private def recMagazine : APARecord :=
  { id := c "m1", apaSection := .ch10_1_magazine
    creators := [p "Berger" "N."]
    date := .published { year := 2023, month := some 3 }
    title := { tokens := [pw "Glacier", pw "Monitoring", pw "from", pw "Orbit"] }
    containerTitle := some { text := c "Earth Today" }
    volume := some (c "48"), issue := some (c "3")
    locator := some (.single 30) }

theorem apa_10_1_magazine_example :
    (renderReference recMagazine none).plainChars =
    ch ["Berger, N. (2023, March). Glacier monitoring from orbit. Earth Today, 48(3), 30."] := by decide

private def recNewspaper : APARecord :=
  { id := c "n1", apaSection := .ch10_1_newspaper
    creators := [p "Okafor" "T."]
    date := .published { year := 2024, month := some 5, day := some 14 }
    title := { tokens := [pw "Harbour", pw "sensors", pw "track", pw "storm", pw "surge"] }
    containerTitle := some { text := c "The Coastal Chronicle" }
    url := some (NormalizedUrl.mkUrl "https://example.org/news/harbour-sensors") }

theorem apa_10_1_newspaper_example :
    (renderReference recNewspaper none).plainChars =
    ch ["Okafor, T. (2024, May 14). Harbour sensors track storm surge. ",
        "The Coastal Chronicle. https://example.org/news/harbour-sensors"] := by decide

private def recBlog : APARecord :=
  { id := c "bl1", apaSection := .ch10_1_blog
    creators := [p "Kowalski" "A."]
    date := .published { year := 2024, month := some 6, day := some 2 }
    title := { tokens := [pw "Reproducible", pw "wave", pw "plots"] }
    containerTitle := some { text := c "Open Ocean Notes" }
    url := some (NormalizedUrl.mkUrl "https://example.org/blog/wave-plots") }

theorem apa_10_1_blog_example :
    (renderReference recBlog none).plainChars =
    ch ["Kowalski, A. (2024, June 2). Reproducible wave plots. ",
        "Open Ocean Notes. https://example.org/blog/wave-plots"] := by decide

private def recBook : APARecord :=
  { id := c "b1", apaSection := .ch10_2_book
    creators := [p "Avery" "M."]
    editors := [p "Nolan" "E."]
    translators := [p "Nolan" "E."]
    date := .published { year := 2023 }
    originalDate := some { year := 1920 }
    title := { tokens := [pw "Foundations", pw "of", pw "Acoustics"] }
    volumeTitle := some (c "Underwater propagation")
    edition := some (c "2nd ed.")
    volume := some (c "2")
    publisher := some (c "Northbridge Press") }

theorem apa_10_2_book_example :
    (renderReference recBook none).plainChars =
    ch ["Avery, M. (2023). Foundations of acoustics: Vol. 2. Underwater propagation ",
        "(E. Nolan, Ed. & Trans.; 2nd ed.). Northbridge Press. (Original work published 1920)"] := by decide

private def recRefWork : APARecord :=
  { id := c "rw1", apaSection := .ch10_2_reference_work
    creators := [.organisation { name := c "Marine Lexicon Committee" }]
    date := .noDate
    title := { tokens := [pw "Bathymetry"] }
    containerTitle := some { text := c "Encyclopedia of coastal terms" }
    url := some (NormalizedUrl.mkUrl "https://example.org/dict/bathymetry")
    accessedDate := some { year := 2025, month := some 5, day := some 14 }
    isDynamicWeb := true }

theorem apa_10_2_reference_work_example :
    (renderReference recRefWork none).plainChars =
    ch ["Marine Lexicon Committee. (n.d.). Bathymetry. In Encyclopedia of coastal terms. ",
        "Retrieved May 14, 2025, from https://example.org/dict/bathymetry"] := by decide

private def recChapter : APARecord :=
  { id := c "ch1", apaSection := .ch10_3_chapter
    creators := [p "Diaz" "S."]
    editors := [p "Nolan" "E.", p "Silva" "T."]
    date := .published { year := 2022 }
    title := { tokens := [pw "Estuary", pw "sediment", pw "transport"] }
    containerTitle := some { text := c "Handbook of coastal engineering" }
    edition := some (c "2nd ed.")
    locator := some (.numericRange 12 34)
    publisher := some (c "Harbour Press") }

theorem apa_10_3_chapter_example :
    (renderReference recChapter none).plainChars =
    ch ["Diaz, S. (2022). Estuary sediment transport. ",
        "In E. Nolan & T. Silva (Eds.), Handbook of coastal engineering (2nd ed., pp. 12–34). ",
        "Harbour Press."] := by decide

private def recReport : APARecord :=
  { id := c "rep1", apaSection := .ch10_4_report
    creators := [.organisation { name := c "Coastal Hazards Unit", parentName := some (c "Department of Maritime Affairs") }]
    date := .published { year := 2024 }
    title := { tokens := [pw "Flood", pw "barrier", pw "resilience"] }
    reportNumber := some (c "123")
    genre := some (c "policy brief")
    url := some (NormalizedUrl.mkUrl "https://example.org/reports/123") }

theorem apa_10_4_report_example :
    (renderReference recReport none).plainChars =
    ch ["Coastal Hazards Unit. (2024). Flood barrier resilience (Policy Brief No. 123). ",
        "Department of Maritime Affairs. https://example.org/reports/123"] := by decide

private def recStandard : APARecord :=
  { id := c "std1", apaSection := .ch10_4_standard
    creators := [.organisation { name := c "International Standards Body" }]
    date := .published { year := 2021 }
    title := { tokens := [pw "Marine", pw "sensor", pw "calibration"] }
    partLabel := some (c "ISO Standard No. 45001:2021")
    url := some (NormalizedUrl.mkUrl "https://example.org/standards/45001") }

theorem apa_10_4_standard_example :
    (renderReference recStandard none).plainChars =
    ch ["International Standards Body. (2021). Marine sensor calibration ",
        "(ISO Standard No. 45001:2021). https://example.org/standards/45001"] := by decide

private def recPressRelease : APARecord :=
  { id := c "pr1", apaSection := .ch10_4_press_release
    creators := [.organisation { name := c "Harbour Authority" }]
    date := .published { year := 2024, month := some 8, day := some 9 }
    title := { tokens := [pw "New", pw "tide", pw "gauges", pw "deployed"] }
    publisher := some (c "Harbour Authority")
    url := some (NormalizedUrl.mkUrl "https://example.org/press/tide-gauges") }

theorem apa_10_4_press_release_example :
    (renderReference recPressRelease none).plainChars =
    ch ["Harbour Authority. (2024, August 9). New tide gauges deployed [Press release]. ",
        "https://example.org/press/tide-gauges"] := by decide

private def recProceedings : APARecord :=
  { id := c "cp1", apaSection := .ch10_5_proceedings
    creators := [p "Lin" "W."]
    editors := [p "Brooks" "H."]
    date := .published { year := 2023 }
    title := { tokens := [pw "Real-time", pw "buoy", pw "telemetry"] }
    containerTitle := some { text := c "Proceedings of the coastal sensing symposium" }
    locator := some (.numericRange 12 20)
    publisher := some (c "Ocean Press") }

theorem apa_10_5_proceedings_example :
    (renderReference recProceedings none).plainChars =
    ch ["Lin, W. (2023). Real-time buoy telemetry. ",
        "In H. Brooks (Ed.), Proceedings of the coastal sensing symposium (pp. 12–20). Ocean Press."] := by decide

private def recPresentation : APARecord :=
  { id := c "cp2", apaSection := .ch10_5_presentation
    creators := [p "Sato" "K."]
    date := .published { year := 2024, month := some 7, day := some 14, endDay := some 18 }
    title := { tokens := [pw "Adaptive", pw "breakwater", pw "models"] }
    conferenceName := some (c "Annual Maritime Congress")
    conferenceLocation := some (c "Bristol, United Kingdom") }

theorem apa_10_5_presentation_example :
    (renderReference recPresentation none).plainChars =
    ch ["Sato, K. (2024, July 14–18). Adaptive breakwater models [Conference presentation]. ",
        "Annual Maritime Congress, Bristol, United Kingdom."] := by decide

private def recThesisPub : APARecord :=
  { id := c "th1", apaSection := .ch10_6_published
    creators := [p "Alvarez" "C."]
    date := .published { year := 2023 }
    title := { tokens := [pw "Wave", pw "energy", pw "arrays", pw "in", pn "North", pn "Sea"] }
    reportNumber := some (c "28451234")
    institution := some (c "University of Northbridge")
    archive := some (c "ProQuest Dissertations Publishing")
    url := some (NormalizedUrl.mkUrl "https://example.org/dissertations/28451234") }

theorem apa_10_6_published_example :
    (renderReference recThesisPub none).plainChars =
    ch ["Alvarez, C. (2023). Wave energy arrays in North Sea ",
        "(Publication No. 28451234) [Doctoral dissertation, University of Northbridge]. ",
        "ProQuest Dissertations Publishing. https://example.org/dissertations/28451234"] := by decide

private def recThesisUnpub : APARecord :=
  { id := c "th2", apaSection := .ch10_6_unpublished
    creators := [p "Farah" "N."]
    date := .published { year := 2022 }
    title := { tokens := [pw "Saltmarsh", pw "carbon", pw "budgets"] }
    institution := some (c "University of Northbridge") }

theorem apa_10_6_unpublished_example :
    (renderReference recThesisUnpub none).plainChars =
    ch ["Farah, N. (2022). Saltmarsh carbon budgets [Unpublished doctoral dissertation]. ",
        "University of Northbridge."] := by decide

private def recJournalSeason : APARecord :=
  { id := c "j_sea", apaSection := .ch10_1_journal
    creators := [p "Keller" "D."]
    date := .published { year := 2023, season := some (c "Winter") }
    title := { tokens := [pw "Seasonal", pw "dune", pw "profiles"] }
    containerTitle := some { text := c "Coastal Notes Quarterly" }
    issue := some (c "12")
    locator := some (.numericRange 10 18) }

theorem apa_10_1_journal_season_example :
    (renderReference recJournalSeason none).plainChars =
    ch ["Keller, D. (2023, Winter). Seasonal dune profiles. ",
        "Coastal Notes Quarterly, (12), 10–18."] := by decide

private def recJournalAbstract : APARecord :=
  { id := c "j_abs", apaSection := .ch10_1_journal
    creators := [p "Ramos" "J."]
    date := .published { year := 2021 }
    title := { tokens := [pw "Estuary", pw "flow", pw "summary"] }
    archiveId := some (c "Accession No. 20210042")
    genre := some (c "Abstract from Harbour Abstracts")
    containerTitle := some { text := c "Marine Digest" }
    volume := some (c "9"), issue := some (c "2")
    locator := some (.numericRange 3 7) }

theorem apa_10_1_journal_abstract_archive_id_example :
    (renderReference recJournalAbstract none).plainChars =
    ch ["Ramos, J. (2021). Estuary flow summary (Accession No. 20210042) ",
        "[Abstract from Harbour Abstracts]. Marine Digest, 9(2), 3–7."] := by decide

private def recBookIllus : APARecord :=
  { id := c "b_ill", apaSection := .ch10_2_book
    creators := [p "Mendes" "L."]
    otherContributors := [.person { surname := c "Park", initials := c "N.", role := .illustrator }]
    date := .published { year := 2022 }
    title := { tokens := [pw "Harbour", pw "lanterns"] }
    publisher := some (c "Bayside Press") }

theorem apa_10_2_book_illustrator_example :
    (renderReference recBookIllus none).plainChars =
    ch ["Mendes, L. (2022). Harbour lanterns (N. Park, Illus.). Bayside Press."] := by decide

private def recRefWorkFullDate : APARecord :=
  { id := c "rw_fd", apaSection := .ch10_2_reference_work
    date := .published { year := 2023, month := some 11, day := some 4 }
    title := { tokens := [pw "Tidal", pw "bore"] }
    containerTitle := some { text := c "Open coastal wiki" }
    url := some (NormalizedUrl.mkUrl "https://example.org/wiki/tidal-bore") }

theorem apa_10_2_reference_work_full_date_example :
    (renderReference recRefWorkFullDate none).plainChars =
    ch ["Tidal bore. (2023, November 4). In Open coastal wiki. ",
        "https://example.org/wiki/tidal-bore"] := by decide

private def recRefWorkApp : APARecord :=
  { id := c "rw_app", apaSection := .ch10_2_reference_work
    creators := [.organisation { name := c "Harbour Reference Group" }]
    date := .published { year := 2025 }
    title := { tokens := [pw "Salinity"] }
    containerTitle := some { text := c "Harbour lexicon" }
    version := some (c "4.2.1")
    genre := some (c "Mobile app")
    publisher := some (c "Example Store")
    url := some (NormalizedUrl.mkUrl "https://example.org/app/lexicon") }

theorem apa_10_2_reference_work_app_version_genre_example :
    (renderReference recRefWorkApp none).plainChars =
    ch ["Harbour Reference Group. (2025). Salinity. ",
        "In Harbour lexicon (Version 4.2.1) [Mobile app]. ",
        "Example Store. https://example.org/app/lexicon"] := by decide

private def recReportAgencyPrefixed : APARecord :=
  { id := c "rep_ag", apaSection := .ch10_4_report
    creators := [.organisation { name := c "Maritime Office" }]
    date := .published { year := 2024 }
    title := { tokens := [pw "Harbour", pw "chart", pw "notes"] }
    reportNumber := some (c "Maritime Office Publication No. 24-109")
    url := some (NormalizedUrl.mkUrl "https://example.org/reports/24-109") }

theorem apa_10_4_report_agency_prefixed_number_example :
    (renderReference recReportAgencyPrefixed none).plainChars =
    ch ["Maritime Office. (2024). Harbour chart notes ",
        "(Maritime Office Publication No. 24-109). https://example.org/reports/24-109"] := by decide

private def recReportArchive : APARecord :=
  { id := c "rep_arc", apaSection := .ch10_4_report
    creators := [p "Nolan" "E."]
    date := .published { year := 2023 }
    title := { tokens := [pw "Buoy", pw "drift", pw "findings"] }
    archiveId := some (c "EX901234")
    archive := some (c "Coastal Archive")
    url := some (NormalizedUrl.mkUrl "https://example.org/archive/EX901234") }

theorem apa_10_4_report_archive_example :
    (renderReference recReportArchive none).plainChars =
    ch ["Nolan, E. (2023). Buoy drift findings (EX901234). ",
        "Coastal Archive. https://example.org/archive/EX901234"] := by decide

private def recNewspaperPrint : APARecord :=
  { id := c "n_pr", apaSection := .ch10_1_newspaper
    creators := [p "Okafor" "T."]
    date := .published { year := 2024, month := some 5, day := some 14 }
    title := { tokens := [pw "Harbour", pw "sensors", pw "track", pw "storm", pw "surge"] }
    containerTitle := some { text := c "The Coastal Chronicle" }
    locator := some (.list [c "B1", c "B4"]) }

theorem apa_10_1_newspaper_print_and_online_punctuation :
    let doc : APADocument :=
      { records := [recNewspaperPrint]
        clusters := [{ id := c "cl_n", mode := .parenthetical,
                       items := [{ recordId := c "n_pr", locator := some (.single 4) }] }] }
    renderReference recNewspaper none =
      [ StyledText.plainRun (c "Okafor, T. (2024, May 14). Harbour sensors track storm surge. "),
        StyledText.italicRun (c "The Coastal Chronicle"),
        StyledText.plainRun (c ". https://example.org/news/harbour-sensors") ] ∧
    renderReference recNewspaperPrint none =
      [ StyledText.plainRun (c "Okafor, T. (2024, May 14). Harbour sensors track storm surge. "),
        StyledText.italicRun (c "The Coastal Chronicle"),
        StyledText.plainRun (c ", B1, B4.") ] ∧
    ((planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Okafor, 2024, p. 4)"]) := by decide

end CampCite.APA7.Proofs
