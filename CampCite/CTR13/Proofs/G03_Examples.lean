import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G03_Conferences

namespace CampCite.CTR13.Proofs.G03Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def mkP (sur ini : String) (role : ContributorRole := .author)
    (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2, role := role }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

-- G3.1 Published full conference proceedings
private def recG3_1 : CTRRecord :=
  { id := c "g3_1_proc"
    ctrSection := .g03 .g3_1
    creators := [mkP "Okafor" "T." .editor, mkP "Nolan" "R." .editor]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "data"), .plainWord (c "forum")] }
    venue := some (c "Bristol")
    eventDate := some (c "10–12 June")
    publisher := some (c "Harbour")
    url := some (u "https://example.org/c24")
    accessedDate := some { year := 2025, month := some 1, day := some 8 } }

theorem g3_1_proceedings_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_1 recG3_1 none)) =
      [ (.plain, ch ["Okafor, T. and Nolan, R. (eds) (2024) "]),
        (.italic, ch ["Coastal data forum"]),
        (.plain, ch [". Bristol, 10–12 June. Harbour. Available at: https://example.org/c24 (Accessed: 8 January 2025)."]) ] := rfl

-- G3.2 Published conference paper
private def recG3_2 : CTRRecord :=
  { id := c "g3_2_paper"
    ctrSection := .g03 .g3_2
    creators := [mkP "Kerr" "L.", mkP "Zou" "W."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Sensor"), .plainWord (c "drift"), .plainWord (c "models")] }
    containerTitle := some { text := c "Proceedings of the Coastal Data Forum" }
    venue := some (c "Portside Hall, Bristol")
    eventDate := some (c "10–12 June")
    publisher := some (c "Harbour Press")
    locator := some (.numericRange 112 124) }

theorem g3_2_paper_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_2 recG3_2 none)) =
      [ (.plain, ch ["Kerr, L. and Zou, W. (2024) 'Sensor drift models', "]),
        (.italic, ch ["Proceedings of the Coastal Data Forum"]),
        (.plain, ch [". Portside Hall, Bristol, 10–12 June. Harbour Press, pp. 112–124."]) ] := rfl

-- G3.3 Full conference proceedings published in journal
private def recG3_3 : CTRRecord :=
  { id := c "g3_3_jproc"
    ctrSection := .g03 .g3_3
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Papers"), .plainWord (c "from"), .plainWord (c "the"),
      .plainWord (c "marine"), .plainWord (c "optics"), .plainWord (c "meeting")] }
    venue := some (c "Cardiff")
    eventDate := some (c "4–5 May 2022")
    containerTitle := some { text := c "Journal of Ocean Optics" }
    volume := some (c "18")
    issue := some (c "4")
    locator := some (.alphaRange (c "S1") (c "S90"))
    doi := some (u "https://doi.org/10.5555/example.joo.2023.s1") }

theorem g3_3_jproc_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_3 recG3_3 none)) =
      [ (.plain, ch ["'Papers from the marine optics meeting, Cardiff, 4–5 May 2022' (2023) "]),
        (.italic, ch ["Journal of Ocean Optics"]),
        (.plain, ch [", 18(4), pp. S1–S90. Available at: https://doi.org/10.5555/example.joo.2023.s1"]) ] := rfl

-- G3.4 Individual conference paper published in journal
private def recG3_4 : CTRRecord :=
  { id := c "g3_4_jpaper"
    ctrSection := .g03 .g3_4
    creators := [mkP "Dutta" "A."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Buoy"), .plainWord (c "lifecycles")] }
    description := some (c "from Baltic Telemetry Forum, Gdansk, 7–9 September")
    containerTitle := some { text := c "Maritime Sensors Review" }
    volume := some (c "7")
    locator := some (.articleNumber (c "14"))
    doi := some (u "https://doi.org/10.5555/example.msr.14") }

theorem g3_4_jpaper_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_4 recG3_4 none)) =
      [ (.plain, ch ["Dutta, A. (2024) 'Buoy lifecycles' ",
          "(from Baltic Telemetry Forum, Gdansk, 7–9 September), "]),
        (.italic, ch ["Maritime Sensors Review"]),
        (.plain, ch [", 7, article 14. Available at: https://doi.org/10.5555/example.msr.14"]) ] := rfl

-- G3.5 Conference poster presentation
private def recG3_5 : CTRRecord :=
  { id := c "g3_5_poster"
    ctrSection := .g03 .g3_5
    creators := [mkP "Silva" "M."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Estuary"), .plainWord (c "salinity"), .plainWord (c "maps")] }
    containerTitle := some { text := c "Annual Hydrology Assembly" }
    venue := some (c "Leeds")
    eventDate := some (c "18 July")
    url := some (u "https://example.org/posters/silva24")
    accessedDate := some { year := 2025, month := some 2, day := some 3 } }

theorem g3_5_poster_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_5 recG3_5 none)) =
      [ (.plain, ch ["Silva, M. (2024) 'Estuary salinity maps' [Poster presentation]. "]),
        (.italic, ch ["Annual Hydrology Assembly"]),
        (.plain, ch [", Leeds, 18 July. Available at: https://example.org/posters/silva24 (Accessed: 3 February 2025)."]) ] := rfl

-- G3.6 Live lecture / unpublished conference presentation
private def recG3_6 : CTRRecord :=
  { id := c "g3_6_live"
    ctrSection := .g03 .g3_6
    creators := [mkP "Bauer" "H."]
    date := .published { year := 2024, month := some 3, day := some 14 }
    title := { tokens := [.plainWord (c "Mapping"), .plainWord (c "river"), .plainWord (c "basins")] }
    containerTitle := some { text := c "Northern Cartography Forum" }
    venue := some (c "York") }

theorem g3_6_live_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G03.format true .g3_6 recG3_6 none)) =
      [ (.plain, ch ["Bauer, H. (2024) 'Mapping river basins' [Lecture]. "]),
        (.italic, ch ["Northern Cartography Forum"]),
        (.plain, ch [", York, 14 March."]) ] := rfl

end CampCite.CTR13.Proofs.G03Examples
