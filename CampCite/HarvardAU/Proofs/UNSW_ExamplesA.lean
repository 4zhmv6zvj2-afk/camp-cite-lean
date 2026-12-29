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

private def exJournal : HarvardAURecord :=
  { id := c "ex_jn", harvardSection := .unsw_journal
    creators := [p "Patel" "R. K.", p "Chen" "L."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "Sediment"), .plainWord (c "Transport")] }
    containerTitle := some { text := c "journal of coastal science" }
    volume := some (c "18"), issue := some (c "3")
    locator := some (.numericRange 112 128)
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jcs.2024") }

theorem unsw_ex_journal :
    (renderReference exJournal none).plainChars =
    ch ["Patel, RK & Chen, L 2024, 'Coastal sediment transport', ",
        "Journal of Coastal Science, vol. 18, no. 3, pp. 112-128, DOI:10.5555/example.jcs.2024."] := rfl

private def exBook : HarvardAURecord :=
  { id := c "ex_bk", harvardSection := .unsw_book
    creators := [p "Kerr" "G."]
    date := .published { year := 2020 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "Basins")] }
    edition := some (c "3rd")
    publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") }

theorem unsw_ex_book :
    (renderReference exBook none).plainChars =
    ch ["Kerr, G 2020, Tidal basins, 3rd edn, Harbour Press, Sydney."] := rfl

private def exChapter : HarvardAURecord :=
  { id := c "ex_ch", harvardSection := .unsw_book_chapter
    creators := [p "Silva" "M."]
    editors := [p "Hudson" "W."]
    date := .published { year := 2021 }
    title := { tokens := [.plainWord (c "Estuary"), .plainWord (c "Mapping")] }
    containerTitle := some { text := c "Marine Field Methods" }
    publisher := some (c "Bayside Press"), publisherPlace := some (c "Melbourne")
    locator := some (.numericRange 45 60) }

theorem unsw_ex_book_chapter :
    (renderReference exChapter none).plainChars =
    ch ["Silva, M 2021, 'Estuary mapping', in W Hudson (ed.), ",
        "Marine field methods, Bayside Press, Melbourne, pp. 45-60."] := rfl

private def exReportCat : HarvardAURecord :=
  { id := c "ex_rep1", harvardSection := .unsw_report
    creators := [.organisation { name := c "Coastal Statistics Office" }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Annual"), .plainWord (c "Harbour"), .plainWord (c "Census")] }
    reportNumber := some (c "Cat. no. 4102.0")
    publisher := some (c "Coastal Statistics Office"), publisherPlace := some (c "Canberra") }

theorem unsw_ex_report_cat_no :
    (renderReference exReportCat none).plainChars =
    ch ["Coastal Statistics Office 2023, Annual harbour census, ",
        "Cat. no. 4102.0, Coastal Statistics Office, Canberra."] := rfl

private def exReportNum : HarvardAURecord :=
  { id := c "ex_rep2", harvardSection := .unsw_report
    creators := [p "Benson" "T."]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Storm"), .plainWord (c "Surge"), .plainWord (c "Review")] }
    reportNumber := some (c "42")
    institution := some (c "Ocean Research Institute"), publisherPlace := some (c "Brisbane") }

theorem unsw_ex_report_auto_prefix :
    (renderReference exReportNum none).plainChars =
    ch ["Benson, T 2022, Storm surge review, Report No. 42, Ocean Research Institute, Brisbane."] := rfl

private def exThesisDb : HarvardAURecord :=
  { id := c "ex_th", harvardSection := .unsw_thesis
    creators := [p "Nolan" "E."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Seagrass"), .plainWord (c "Recovery"), .plainWord (c "Models")] }
    institution := some (c "University of Bayside")
    archive := some (c "ProQuest Dissertations")
    accessedDate := some { year := 2025, month := some 3, day := some 10 } }

theorem unsw_ex_thesis_database :
    (renderReference exThesisDb none).plainChars =
    ch ["Nolan, E 2023, 'Seagrass recovery models', PhD thesis, ",
        "University of Bayside, accessed 10 March 2025 from ProQuest Dissertations."] := by decide

private def exNewspaper : HarvardAURecord :=
  { id := c "ex_news", harvardSection := .unsw_newspaper
    creators := [p "Grant" "A."]
    date := .published { year := 2024, month := some 3, day := some 7 }
    title := { tokens := [.plainWord (c "Port"), .plainWord (c "Expansion"), .plainWord (c "Approved")] }
    containerTitle := some { text := c "the sydney coastal herald" }
    locator := some (.single 21) }

theorem unsw_ex_newspaper :
    (renderReference exNewspaper none).plainChars =
    ch ["Grant, A 2024, 'Port expansion approved', The Sydney Coastal Herald, 7 March, p. 21."] := rfl

private def exWebSameEntity : HarvardAURecord :=
  { id := c "ex_web", harvardSection := .unsw_webpage
    creators := [.organisation { name := c "Marine Conservation Council" }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Reef"), .plainWord (c "Protection"), .plainWord (c "Guidelines")] }
    containerTitle := some { text := c "Marine Conservation Council" }
    url := some (NormalizedUrl.mkUrl "https://example.org/reef-guidelines")
    accessedDate := some { year := 2025, month := some 2, day := some 14 } }

theorem unsw_ex_webpage_same_entity_omitted :
    (renderReference exWebSameEntity none).plainChars =
    ch ["Marine Conservation Council 2024, Reef protection guidelines, ",
        "accessed 14 February 2025, <https://example.org/reef-guidelines>."] := by decide

private def exSocialReal : HarvardAURecord :=
  { id := c "ex_soc1", harvardSection := .unsw_social_media
    creators := [p "Mercer" "J."]
    date := .published { year := 2024, month := some 3, day := some 7 }
    title := { tokens := [.plainWord (c "New"), .plainWord (c "coastal"), .plainWord (c "monitoring"), .plainWord (c "buoy"), .plainWord (c "deployed")] }
    containerTitle := some { text := c "X" }
    url := some (NormalizedUrl.mkUrl "https://example.org/posts/101")
    accessedDate := some { year := 2024, month := some 4, day := some 15 } }

theorem unsw_ex_social_media_real_name :
    (renderReference exSocialReal none).plainChars =
    ch ["Mercer, J 2024, 'New coastal monitoring buoy deployed', ",
        "X post, 7 March, accessed 15 April 2024, <https://example.org/posts/101>."] := by decide

private def exSocialHandle : HarvardAURecord :=
  { id := c "ex_soc2", harvardSection := .unsw_social_media
    handle := some (c "reefwatch_au")
    date := .published { year := 2024, month := some 5, day := some 2 }
    title := { tokens := [.plainWord (c "Morning"), .plainWord (c "tide"), .plainWord (c "chart")] }
    containerTitle := some { text := c "Instagram" }
    url := some (NormalizedUrl.mkUrl "https://example.org/reel/202")
    accessedDate := some { year := 2024, month := some 5, day := some 3 } }

theorem unsw_ex_social_media_handle_fallback :
    (renderReference exSocialHandle none).plainChars =
    ch ["@reefwatch_au 2024, 'Morning tide chart', Instagram post, ",
        "2 May, accessed 3 May 2024, <https://example.org/reel/202>."] := by decide

private def exSocialCapGenre : HarvardAURecord :=
  { id := c "ex_soc3", harvardSection := .unsw_social_media
    creators := [.organisation { name := c "Civic Cycle Network" }]
    date := .published { year := 2024, month := some 6, day := some 5 }
    title := { tokens := [.plainWord (c "New"), .plainWord (c "riverside"), .plainWord (c "bike"), .plainWord (c "counter"), .plainWord (c "opened")] }
    containerTitle := some { text := c "X" }
    genre := some (c "Post")
    url := some (NormalizedUrl.mkUrl "https://example.org/civiccyclenet/status/88")
    accessedDate := some { year := 2024, month := some 6, day := some 7 } }

theorem unsw_ex_social_media_capitalized_genre :
    (renderReference exSocialCapGenre none).plainChars =
    ch ["Civic Cycle Network 2024, 'New riverside bike counter opened', X post, ",
        "5 June, accessed 7 June 2024, <https://example.org/civiccyclenet/status/88>."] := by decide

private def exSocialMultiWordGenre : HarvardAURecord :=
  { id := c "ex_soc4", harvardSection := .unsw_social_media
    creators := [p "Mercer" "J."]
    date := .published { year := 2024, month := some 6, day := some 8 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "update")] }
    containerTitle := some { text := c "Facebook" }
    genre := some (c "Status Update")
    url := some (NormalizedUrl.mkUrl "https://example.org/posts/404")
    accessedDate := some { year := 2024, month := some 6, day := some 9 } }

theorem unsw_ex_social_media_multiword_genre :
    (renderReference exSocialMultiWordGenre none).plainChars =
    ch ["Mercer, J 2024, 'Harbour update', Facebook status update, ",
        "8 June, accessed 9 June 2024, <https://example.org/posts/404>."] := by decide

private def exSocialPrefixedGenre : HarvardAURecord :=
  { id := c "ex_soc5", harvardSection := .unsw_social_media
    creators := [p "Mercer" "J."]
    date := .published { year := 2024, month := some 6, day := some 10 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "chart")] }
    containerTitle := some { text := c "Instagram" }
    genre := some (c "Instagram Reel")
    url := some (NormalizedUrl.mkUrl "https://example.org/reel/505")
    accessedDate := some { year := 2024, month := some 6, day := some 11 } }

theorem unsw_ex_social_media_platform_prefixed_genre :
    (renderReference exSocialPrefixedGenre none).plainChars =
    ch ["Mercer, J 2024, 'Wave chart', Instagram Reel, ",
        "10 June, accessed 11 June 2024, <https://example.org/reel/505>."] := by decide

private def exNewspaperNoAuthorOnline : HarvardAURecord :=
  { id := c "ex_news_na", harvardSection := .unsw_newspaper
    date := .published { year := 2024, month := some 8, day := some 9 }
    title := { tokens := [.plainWord (c "Ferry"), .plainWord (c "service"), .plainWord (c "expanded")] }
    containerTitle := some { text := c "The Bayside Post" }
    url := some (NormalizedUrl.mkUrl "https://example.org/news/ferry")
    accessedDate := some { year := 2024, month := some 9, day := some 1 } }

theorem unsw_ex_newspaper_unattributed_online :
    let doc : HarvardAUDocument :=
      { records := [exNewspaperNoAuthorOnline]
        clusters := [{ id := c "cl_n", mode := .parenthetical, items := [{ recordId := c "ex_news_na" }] }] }
    (renderReference exNewspaperNoAuthorOnline none).plainChars =
      ch ["'Ferry service expanded', The Bayside Post, 9 August 2024, ",
          "accessed 1 September 2024, <https://example.org/news/ferry>."] ∧
    ((planDocument doc).renderedClusters.head?.map (fun rc => rc.content)) =
      some [ StyledText.plainRun (c "("),
             StyledText.italicRun (c "The Bayside Post"),
             StyledText.plainRun (c " 2024)") ] := by decide

private def exNewspaperNoAuthorDb : HarvardAURecord :=
  { id := c "ex_news_db", harvardSection := .unsw_newspaper
    date := .published { year := 2022, month := some 10, day := some 14 }
    title := { tokens := [.plainWord (c "Dock"), .plainWord (c "charter"), .plainWord (c "updated")] }
    containerTitle := some { text := c "Harbour Daily" }
    locator := some (.single 4)
    archive := some (c "Example News Archive")
    accessedDate := some { year := 2025, month := some 5, day := some 3 } }

theorem unsw_ex_newspaper_unattributed_database :
    (renderReference exNewspaperNoAuthorDb none).plainChars =
    ch ["'Dock charter updated', Harbour Daily, 14 October 2022, p. 4, ",
        "accessed 3 May 2025 from Example News Archive."] := by decide

private def exOnlineEbook : HarvardAURecord :=
  { id := c "ex_ebk", harvardSection := .unsw_book
    editors := [p "Patel" "R."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "field"), .plainWord (c "notes")] }
    genre := some (c "e-book")
    url := some (NormalizedUrl.mkUrl "https://example.org/ebooks/coastal-notes")
    accessedDate := some { year := 2025, month := some 1, day := some 12 } }

theorem unsw_ex_book_online_ebook_and_no_place_warning :
    (renderReference exOnlineEbook none).plainChars =
      ch ["Patel, R (ed.) 2024, Coastal field notes, e-book, ",
          "accessed 12 January 2025, <https://example.org/ebooks/coastal-notes>."] ∧
    ((planDocument { records := [exOnlineEbook], clusters := [] }).diagnostics.all
      (fun d => d.code != c "MISSING_PUBLISHER_PLACE")) = true := by decide

private def exReportGenreOnly : HarvardAURecord :=
  { id := c "ex_rep_g", harvardSection := .unsw_report
    creators := [.organisation { name := c "Harbour Council" }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Safe"), .plainWord (c "boating"), .plainWord (c "guide")] }
    genre := some (c "Brochure")
    publisher := some (c "Harbour Council"), publisherPlace := some (c "Sydney") }

theorem unsw_ex_report_genre_without_number :
    (renderReference exReportGenreOnly none).plainChars =
    ch ["Harbour Council 2024, Safe boating guide, brochure, Harbour Council, Sydney."] := by decide

private def exJournalQuestion : HarvardAURecord :=
  { id := c "ex_jn_q", harvardSection := .unsw_journal
    creators := [p "Cho" "E."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Is"), .plainWord (c "this"), .plainWord (c "stable"),
                          .punct (c "?"), .plainWord (c "Long-term"), .plainWord (c "trends")] }
    containerTitle := some { text := c "Estuary Review" }
    issue := some (c "7") }

theorem unsw_ex_journal_question_mark_cap :
    (renderReference exJournalQuestion none).plainChars =
    ch ["Cho, E 2024, 'Is this stable? Long-term trends', Estuary Review, no. 7."] := by decide

private def exEbookReaderDoi : HarvardAURecord :=
  { id := c "ex_ebk_doi", harvardSection := .unsw_book
    creators := [p "Bramwell" "A."]
    date := .published { year := 2018 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "Charts")] }
    version := some (c "Adobe Digital Editions version")
    accessedDate := some { year := 2020, month := some 8, day := some 20 }
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.ebook.2018") }

private def exBookDoiNoAccessed : HarvardAURecord :=
  { id := c "ex_bk_doi", harvardSection := .unsw_book
    creators := [p "Bramwell" "A."]
    date := .published { year := 2018 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "Charts")] }
    publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney")
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.ebook.2018") }

theorem unsw_ex_book_ebook_reader_doi_accessed :
    (renderReference exEbookReaderDoi none).plainChars =
      ch ["Bramwell, A 2018, Tidal charts, Adobe Digital Editions version, ",
          "accessed 20 August 2020, DOI:10.5555/example.ebook.2018."] ∧
    (renderReference exBookDoiNoAccessed none).plainChars =
      ch ["Bramwell, A 2018, Tidal charts, Harbour Press, Sydney, ",
          "DOI:10.5555/example.ebook.2018."] ∧
    ((planDocument { records := [exBookDoiNoAccessed], clusters := [] }).diagnostics.all
      (fun d => d.code != c "MISSING_ACCESSED_DATE")) = true := by decide

end CampCite.HarvardAU.Proofs
