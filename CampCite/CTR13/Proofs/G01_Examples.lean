import CampCite.CTR13.Plan

namespace CampCite.CTR13.Proofs.G01Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def mkPerson (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide)
    (role : ContributorRole := .author) (part : Option CleanText := none) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2, particle := part, role := role }

private def pubDate (y : Nat) : DateStatus := .published { year := y }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

-- G1.1 Printed book (single author, edition, no publisher place)
private def recG1_1_single : CTRRecord :=
  { id := c "g1_1_single"
    ctrSection := .g01 .g1_1
    creators := [mkPerson "Patel" "R."]
    date := pubDate 2022
    title := { tokens := [.plainWord (c "Foundations"), .plainWord (c "of"),
      .plainWord (c "coastal"), .plainWord (c "engineering"), .punct (c ":"),
      .plainWord (c "Practical"), .plainWord (c "methods"), .plainWord (c "in"),
      .properNoun (c "Scotland")] }
    edition := some (c "2nd edn.")
    publisher := some (c "Northbridge Press") }

theorem g1_1_single_reference :
    (renderReference true recG1_1_single none).plainChars =
      ch ["Patel, R. (2022) ", "Foundations of coastal engineering: ",
          "practical methods in Scotland.", " 2nd edn. Northbridge Press."] := rfl

-- G1.1 Three authors (no Oxford comma before `and`)
private def recG1_1_three : CTRRecord :=
  { id := c "g1_1_three"
    ctrSection := .g01 .g1_1
    creators := [mkPerson "Chen" "L.", mkPerson "Kowalski" "M.", mkPerson "Nkosi" "T."]
    date := pubDate 2023
    title := { tokens := [.plainWord (c "Urban"), .plainWord (c "hydrology")] }
    publisher := some (c "Harbour Academic") }

theorem g1_1_three_reference :
    (renderReference true recG1_1_three none).plainChars =
      ch ["Chen, L., Kowalski, M. and Nkosi, T. (2023) ", "Urban hydrology. Harbour Academic."] := rfl

-- G1.1 No author book (title-led, italic)
private def recG1_1_no_author : CTRRecord :=
  { id := c "g1_1_no_author"
    ctrSection := .g01 .g1_1
    date := pubDate 2021
    title := { tokens := [.plainWord (c "Handbook"), .plainWord (c "of"), .plainWord (c "marine"), .plainWord (c "surveying")] }
    publisher := some (c "Tidewater Press") }

theorem g1_1_no_author_reference :
    (renderReference true recG1_1_no_author none).plainChars =
      ch ["Handbook of marine surveying (2021) ", "Tidewater Press."] := rfl

-- G1.1 Corporate author + DOI (no trailing dot after DOI)
private def recG1_1_corp_doi : CTRRecord :=
  { id := c "g1_1_corp_doi"
    ctrSection := .g01 .g1_1
    creators := [.organisation { name := c "Northern Transport Council" }]
    date := pubDate 2024
    title := { tokens := [.plainWord (c "Rail"), .plainWord (c "electrification"), .plainWord (c "standards")] }
    publisher := some (c "Northern Transport Council")
    doi := some (u "https://doi.org/10.5555/example.rail.2024") }

theorem g1_1_corp_doi_reference :
    (renderReference true recG1_1_corp_doi none).plainChars =
      ch ["Northern Transport Council (2024) ", "Rail electrification standards. ",
          "Northern Transport Council. ", "Available at: https://doi.org/10.5555/example.rail.2024"] := rfl

-- G1.2 Reprint / facsimile edition
private def recG1_2_reprint : CTRRecord :=
  { id := c "g1_2_reprint"
    ctrSection := .g01 .g1_2
    creators := [mkPerson "Vance" "E."]
    date := pubDate 1954
    title := { tokens := [.plainWord (c "Northern"), .plainWord (c "botanical"), .plainWord (c "sketches")] }
    reprintNote := some (c "Reprint, Alder House, 2020.") }

theorem g1_2_reprint_reference :
    (renderReference true recG1_2_reprint none).plainChars =
      ch ["Vance, E. (1954) Northern botanical sketches. ", "Reprint, Alder House, 2020."] := rfl

-- G1.3 Unpaginated ebook with URL and Accessed date
private def recG1_3_ebook : CTRRecord :=
  { id := c "g1_3_ebook"
    ctrSection := .g01 .g1_3
    creators := [mkPerson "Sato" "K."]
    date := pubDate 2023
    title := { tokens := [.plainWord (c "Digital"), .plainWord (c "archiving"), .plainWord (c "essentials")] }
    publisher := some (c "Meridian Digital")
    url := some (u "https://example.org/ebooks/archiving")
    accessedDate := some { year := 2025, month := some 5, day := some 14 } }

theorem g1_3_ebook_reference :
    runsSpec (renderReference true recG1_3_ebook none) =
      [ (.plain, ch ["Sato, K. (2023) "]),
        (.italic, ch ["Digital archiving essentials"]),
        (.plain, ch [". Meridian Digital. ", "Available at: https://example.org/ebooks/archiving ", "(Accessed: 14 May 2025)."]) ] := rfl

-- G1.4 Audiobook
private def recG1_4_audio : CTRRecord :=
  { id := c "g1_4_audio"
    ctrSection := .g01 .g1_4
    creators := [mkPerson "Lindqvist" "A."]
    date := pubDate 2022
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "voices")] }
    narrator := some (c "H. Grant")
    collectionName := some (c "SoundShelf")
    accessedDate := some { year := 2025, month := some 3, day := some 8 } }

theorem g1_4_audio_reference :
    runsSpec (renderReference true recG1_4_audio none) =
      [ (.plain, ch ["Lindqvist, A. (2022) "]),
        (.italic, ch ["Harbour voices"]),
        (.plain, ch [". Narrated by H. Grant [Audiobook]. ", "Available at: SoundShelf (Accessed: 8 March 2025)."]) ] := rfl

-- G1.5 Multi-volume work
private def recG1_5_multivol : CTRRecord :=
  { id := c "g1_5_multivol"
    ctrSection := .g01 .g1_5
    creators := [mkPerson "O'Connor" "D."]
    date := .published { year := 2018, endYear := some 2022 }
    title := { tokens := [.plainWord (c "Maritime"), .plainWord (c "trade"), .plainWord (c "records")] }
    edition := some (c "2nd edn.")
    volume := some (c "3 vols")
    publisher := some (c "Celtic Press") }

theorem g1_5_multivol_reference :
    (renderReference true recG1_5_multivol none).plainChars =
      ch ["O'Connor, D. (2018–2022) ", "Maritime trade records. ", "2nd edn. (3 vols). Celtic Press."] := rfl

-- G1.6 Chapter in edited book (initials-first editors, no period after `eds`, en-dash pages)
private def recG1_6_chapter : CTRRecord :=
  { id := c "g1_6_chapter"
    ctrSection := .g01 .g1_6
    creators := [mkPerson "Al-Mansoor" "N."]
    editors := [mkPerson "Bauer" "C.A." (role := .editor), mkPerson "Diaz" "P." (role := .editor)]
    date := pubDate 2024
    title := { tokens := [.plainWord (c "Sensor"), .plainWord (c "calibration"), .plainWord (c "in"), .plainWord (c "estuaries")] }
    containerTitle := some { text := c "Applied Coastal Monitoring" }
    publisher := some (c "Beacon Academic")
    locator := some (.numericRange 112 128) }

theorem g1_6_chapter_reference :
    runsSpec (renderReference true recG1_6_chapter none) =
      [ (.plain, ch ["Al-Mansoor, N. (2024) ", "'Sensor calibration in estuaries', ", "in C.A. Bauer and P. Diaz (eds), "]),
        (.italic, ch ["Applied Coastal Monitoring"]),
        (.plain, ch [". Beacon Academic, pp. 112–128."]) ] := rfl

-- G1.7a Whole edited anthology & G1.7b poem in anthology
private def recG1_7a_anthology : CTRRecord :=
  { id := c "g1_7a_anth"
    ctrSection := .g01 .g1_7a
    creators := [mkPerson "Mori" "H." (role := .editor)]
    date := pubDate 2020
    title := { tokens := [.plainWord (c "Modern"), .plainWord (c "island"), .plainWord (c "verse")] }
    publisher := some (c "Driftwood Press") }

theorem g1_7a_anthology_reference :
    (renderReference true recG1_7a_anthology none).plainChars =
      ch ["Mori, H. (ed.) (2020) ", "Modern island verse. Driftwood Press."] := rfl

private def recG1_7b_poem : CTRRecord :=
  { id := c "g1_7b_poem"
    ctrSection := .g01 .g1_7b
    creators := [mkPerson "Kerr" "J."]
    editors := [mkPerson "Mori" "H." (role := .editor)]
    date := pubDate 2020
    title := { tokens := [.plainWord (c "Winter"), .plainWord (c "pier")] }
    containerTitle := some { text := c "Modern island verse" }
    publisher := some (c "Driftwood Press")
    locator := some (.single 47) }

theorem g1_7b_poem_reference :
    (renderReference true recG1_7b_poem none).plainChars =
      ch ["Kerr, J. (2020) 'Winter pier', ", "in H. Mori (ed.) Modern island verse. ",
          "Driftwood Press, p. 47."] := rfl

-- G1.7c Collection of poems/essays by same author (no editor)
private def recG1_7c_collection : CTRRecord :=
  { id := c "g1_7c_coll"
    ctrSection := .g01 .g1_7c
    creators := [mkPerson "Kerr" "J."]
    date := pubDate 2021
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "sonnets"), .plainWord (c "and"), .plainWord (c "other"), .plainWord (c "poems")] }
    publisher := some (c "Driftwood Press") }

theorem g1_7c_collection_reference :
    runsSpec (renderReference true recG1_7c_collection none) =
      [ (.plain, ch ["Kerr, J. (2021) "]),
        (.italic, ch ["Tidal sonnets and other poems"]),
        (.plain, ch [". Driftwood Press."]) ] := rfl

-- G1.8 Foreign-language book with demoted surname particle
private def recG1_8_foreign : CTRRecord :=
  { id := c "g1_8_foreign"
    ctrSection := .g01 .g1_8
    creators := [mkPerson "Moreau" "C." (part := some (c "de"))]
    date := pubDate 2019
    title := { tokens := [.plainWord (c "Les"), .plainWord (c "jardins"), .plainWord (c "maritimes")] }
    publisher := some (c "Editions du Port") }

theorem g1_8_foreign_reference :
    (renderReference true recG1_8_foreign none).plainChars =
      ch ["Moreau, C. de (2019) ", "Les jardins maritimes. Editions du Port."] := rfl

-- G1.9 Translated book
private def recG1_9_translated : CTRRecord :=
  { id := c "g1_9_trans"
    ctrSection := .g01 .g1_9
    creators := [mkPerson "Berg" "S."]
    date := pubDate 2021
    title := { tokens := [.plainWord (c "Timber"), .plainWord (c "bridges")] }
    originalLanguage := some (c "Norwegian")
    translator := some (c "R. Clarke")
    publisher := some (c "Fjord Press") }

theorem g1_9_translated_reference :
    (renderReference true recG1_9_translated none).plainChars =
      ch ["Berg, S. (2021) Timber bridges. ", "Translated from the Norwegian by R. Clarke. ",
          "Fjord Press."] := rfl

-- G1.10 Ancient text
private def recG1_10_ancient : CTRRecord :=
  { id := c "g1_10_anc"
    ctrSection := .g01 .g1_10
    creators := [mkPerson "Polybius" ""]
    date := pubDate 2010
    title := { tokens := [.plainWord (c "Histories")] }
    translator := some (c "A. Novak")
    publisher := some (c "Classical Library") }

theorem g1_10_ancient_reference :
    (renderReference true recG1_10_ancient none).plainChars =
      ch ["Polybius (2010) Histories ", "(Translated by A. Novak.) Classical Library."] := rfl

-- G1.11 Historical book in online collection
private def recG1_11_hist : CTRRecord :=
  { id := c "g1_11_hist"
    ctrSection := .g01 .g1_11
    creators := [mkPerson "Alden" "W."]
    date := pubDate 1794
    title := { tokens := [.plainWord (c "Observations"), .plainWord (c "on"), .plainWord (c "tides")] }
    collectionName := some (c "Eighteenth Century Archive")
    accessedDate := some { year := 2025, month := some 2, day := some 4 } }

theorem g1_11_hist_reference :
    runsSpec (renderReference true recG1_11_hist none) =
      [ (.plain, ch ["Alden, W. (1794) "]),
        (.italic, ch ["Observations on tides"]),
        (.plain, ch [". Available at: "]),
        (.italic, ch ["Eighteenth Century Archive"]),
        (.plain, ch [" (Accessed: 4 February 2025)."]) ] := rfl

-- G1.12 Sacred text (CTR 13th PDF p. 76: included in References with non-italic title)
private def recG1_12_sacred : CTRRecord :=
  { id := c "g1_12_sacred"
    ctrSection := .g01 .g1_12
    date := pubDate 2015
    title := { tokens := [.properNoun (c "The"), .properNoun (c "New"), .properNoun (c "Revised"), .properNoun (c "Edition")] }
    translator := some (c "A. Novak")
    publisher := some (c "Heritage Press") }

theorem g1_12_sacred_included_in_bib :
    includeInBibliography recG1_12_sacred = true := rfl

theorem g1_12_sacred_reference_non_italic :
    runsSpec (renderReference true recG1_12_sacred none) =
      [ (.plain, ch ["The New Revised Edition (2015) ", "(Translated by A. Novak.) ", "Heritage Press."]) ] := rfl

theorem g1_12_sacred_intext_non_italic :
    runsSpec (InText.renderCluster [recG1_12_sacred] []
      { id := c "cl_sacred", mode := .parenthetical,
        items := [{ recordId := c "g1_12_sacred", locator := some (.statute (c "3:14")) }] }).content =
      [ (.plain, ch ["(The New Revised Edition, 2015, 3:14)"]) ] := rfl

-- G1.13 Graphic novel
private def recG1_13_graphic : CTRRecord :=
  { id := c "g1_13_gfx"
    ctrSection := .g01 .g1_13
    creators := [mkPerson "Tanaka" "Y."]
    date := pubDate 2023
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "lanterns")] }
    illustrator := some (c "K. Ito")
    publisher := some (c "Paperkite Books") }

theorem g1_13_graphic_reference :
    (renderReference true recG1_13_graphic none).plainChars =
      ch ["Tanaka, Y. (2023) Harbour lanterns. ", "Illustrated by K. Ito. Paperkite Books."] := rfl

-- G1.14a Whole play
private def recG1_14a_play : CTRRecord :=
  { id := c "g1_14a_play"
    ctrSection := .g01 .g1_14a
    creators := [mkPerson "Marlowe" "T."]
    editors := [mkPerson "Evans" "G." (role := .editor)]
    date := pubDate 2019
    title := { tokens := [.plainWord (c "The"), .plainWord (c "lighthouse"), .plainWord (c "keeper")] }
    publisher := some (c "Stagecraft Press") }

theorem g1_14a_whole_play_reference :
    (renderReference true recG1_14a_play none).plainChars =
      ch ["Marlowe, T. (2019) The lighthouse keeper. ", "Edited by G. Evans. Stagecraft Press."] := rfl

-- G1.14b Lines within plays (act.scene: line locator in text)
private def recG1_14b_lines : CTRRecord :=
  { id := c "g1_14b_lines"
    ctrSection := .g01 .g1_14b
    creators := [mkPerson "Marlowe" "T."]
    editors := [mkPerson "Evans" "G." (role := .editor)]
    date := pubDate 2019
    title := { tokens := [.plainWord (c "The"), .plainWord (c "lighthouse"), .plainWord (c "keeper")] }
    publisher := some (c "Stagecraft Press") }

theorem g1_14b_play_lines_reference :
    (renderReference true recG1_14b_lines none).plainChars =
      ch ["Marlowe, T. (2019) The lighthouse keeper. ", "Edited by G. Evans. Stagecraft Press."] := rfl

theorem g1_14b_play_lines_intext :
    (InText.renderCluster [recG1_14b_lines] []
      { id := c "cl_play_line", mode := .parenthetical,
        items := [{ recordId := c "g1_14b_lines",
                    locator := some (.actSceneLine (c "2") (c "3") (c "41")) }] }).content.plainChars =
      ch ["(Marlowe, 2019, 2.3: 41)"] := rfl

-- G1.15 Exhibition catalogue
private def recG1_15_catalogue : CTRRecord :=
  { id := c "g1_15_cat"
    ctrSection := .g01 .g1_15
    creators := [.organisation { name := c "Civic Maritime Gallery" }]
    date := pubDate 2024
    title := { tokens := [.plainWord (c "Maps"), .plainWord (c "of"), .plainWord (c "the"), .properNoun (c "North"), .properNoun (c "Sea")] }
    venue := some (c "Civic Maritime Gallery")
    eventDate := some (c "10 May–30 August 2024") }

theorem g1_15_catalogue_reference :
    (renderReference true recG1_15_catalogue none).plainChars =
      ch ["Civic Maritime Gallery (2024) ", "Maps of the North Sea. ",
          "Civic Maritime Gallery, 10 May–30 August 2024 ", "[Exhibition catalogue]."] := rfl

-- G1.16 Event programme
private def recG1_16_programme : CTRRecord :=
  { id := c "g1_16_prog"
    ctrSection := .g01 .g1_16
    creators := [.organisation { name := c "Bay Symphony Orchestra" }]
    date := pubDate 2024
    title := { tokens := [.plainWord (c "Autumn"), .plainWord (c "concert"), .plainWord (c "season")] }
    venue := some (c "Harbour Hall")
    eventDate := some (c "12 October 2024") }

theorem g1_16_programme_reference :
    (renderReference true recG1_16_programme none).plainChars =
      ch ["Bay Symphony Orchestra (2024) ", "Autumn concert season. ",
          "Harbour Hall, 12 October 2024 [Event programme]."] := rfl

end CampCite.CTR13.Proofs.G01Examples
