import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G05_Reviews

namespace CampCite.CTR13.Proofs.G05Examples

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

-- G5.1 Book review
private def recG5_1 : CTRRecord :=
  { id := c "g5_1_bookrev"
    ctrSection := .g05 .g5_1
    creators := [mkP "Gale" "P."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Charting"), .plainWord (c "the"), .plainWord (c "coast")] }
    description := some (c "Tides and harbours")
    recipient := some (c "by R. Patel")
    containerTitle := some { text := c "Marine History Quarterly" }
    volume := some (c "12")
    issue := some (c "3")
    locator := some (.single 48) }

theorem g5_1_book_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_1 recG5_1 none)) =
      [ (.plain, ch ["Gale, P. (2024) 'Charting the coast'. Review of "]),
        (.italic, ch ["Tides and harbours"]),
        (.plain, ch [", by R. Patel. "]),
        (.italic, ch ["Marine History Quarterly"]),
        (.plain, ch [", 12(3), p. 48."]) ] := rfl

-- G5.2 Drama review (untitled review, DOI without accessed)
private def recG5_2 : CTRRecord :=
  { id := c "g5_2_dramarev"
    ctrSection := .g05 .g5_2
    creators := [mkP "Sule" "K."]
    date := .published { year := 2024 }
    description := some (c "The Lantern")
    recipient := some (c "directed by E. Vance")
    venue := some (c "Harbour Theatre, Hull")
    containerTitle := some { text := c "Stage Studies" }
    volume := some (c "30")
    issue := some (c "2")
    locator := some (.numericRange 81 85)
    doi := some (u "https://doi.org/10.5555/example.ss.2024.81") }

theorem g5_2_drama_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_2 recG5_2 none)) =
      [ (.plain, ch ["Sule, K. (2024) Review of "]),
        (.italic, ch ["The Lantern"]),
        (.plain, ch [", directed by E. Vance. Harbour Theatre, Hull. "]),
        (.italic, ch ["Stage Studies"]),
        (.plain, ch [", 30(2), pp. 81–85. Available at: https://doi.org/10.5555/example.ss.2024.81"]) ] := rfl

-- G5.3 Film review
private def recG5_3 : CTRRecord :=
  { id := c "g5_3_filmrev"
    ctrSection := .g05 .g5_3
    creators := [mkP "Price" "J."]
    date := .published { year := 2023, month := some 9, day := some 11 }
    title := { tokens := [.plainWord (c "Winter"), .plainWord (c "signal")] }
    description := some (c "Winter signal")
    recipient := some (c "directed by L. Chen")
    containerTitle := some { text := c "Screen Notes" }
    locator := some (.numericRange 20 21) }

theorem g5_3_film_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_3 recG5_3 none)) =
      [ (.plain, ch ["Price, J. (2023) 'Winter signal'. Review of "]),
        (.italic, ch ["Winter signal"]),
        (.plain, ch [", directed by L. Chen. "]),
        (.italic, ch ["Screen Notes"]),
        (.plain, ch [", 11 September, pp. 20–21."]) ] := rfl

-- G5.4 Musical performance review
private def recG5_4 : CTRRecord :=
  { id := c "g5_4_musicrev"
    ctrSection := .g05 .g5_4
    creators := [mkP "Ward" "D."]
    date := .published { year := 2024, month := some 7, day := some 6 }
    title := { tokens := [.plainWord (c "Evening"), .plainWord (c "quartet")] }
    description := some (c "North Sea Suite")
    recipient := some (c "by M. Kowalski")
    venue := some (c "Civic Hall, York")
    containerTitle := some { text := c "The Daily Post" }
    edition := some (c "Arts section")
    locator := some (.single 15) }

theorem g5_4_music_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_4 recG5_4 none)) =
      [ (.plain, ch ["Ward, D. (2024) 'Evening quartet'. Review of "]),
        (.italic, ch ["North Sea Suite"]),
        (.plain, ch [", by M. Kowalski. Civic Hall, York. "]),
        (.italic, ch ["The Daily Post"]),
        (.plain, ch [" (Arts section), 6 July, p. 15."]) ] := rfl

-- G5.5 Author biographical note / cover blurb (delegates to G1.1)
private def recG5_5 : CTRRecord :=
  { id := c "g5_5_blurb"
    ctrSection := .g05 .g5_5
    creators := [mkP "Lin" "S."]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "paths")] }
    publisher := some (c "Alder Press") }

theorem g5_5_blurb_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_5 recG5_5 none)) =
      [ (.plain, ch ["Lin, S. (2022) "]),
        (.italic, ch ["Coastal paths"]),
        (.plain, ch [". Alder Press."]) ] := rfl

-- G5.6 Second-person cover review comment (delegates to G1.1)
private def recG5_6 : CTRRecord :=
  { id := c "g5_6_cover"
    ctrSection := .g05 .g5_6
    creators := [mkP "Grant" "H."]
    date := .published { year := 2020 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "light")] }
    publisher := some (c "Beacon Books") }

theorem g5_6_cover_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_6 recG5_6 none)) =
      [ (.plain, ch ["Grant, H. (2020) "]),
        (.italic, ch ["Harbour light"]),
        (.plain, ch [". Beacon Books."]) ] := rfl

-- G5.7 Product review
private def recG5_7 : CTRRecord :=
  { id := c "g5_7_prod"
    ctrSection := .g05 .g5_7
    creators := [mkP "Mendez" "A."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Field"), .plainWord (c "compass"), .plainWord (c "MK2"), .plainWord (c "review")] }
    url := some (u "https://example.org/reviews/compass-mk2")
    accessedDate := some { year := 2025, month := some 1, day := some 20 } }

theorem g5_7_product_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G05.format true .g5_7 recG5_7 none)) =
      [ (.plain, ch ["Mendez, A. (2024) "]),
        (.italic, ch ["Field compass mk2 review"]),
        (.plain, ch [". Available at: https://example.org/reviews/compass-mk2 (Accessed: 20 January 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G05Examples
