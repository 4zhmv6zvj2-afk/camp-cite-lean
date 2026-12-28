import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G17_Scientific_Technical

namespace CampCite.CTR13.Proofs.G17Examples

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

private def mkOrg (name : String) (h : isCleanChars name.toList = true := by decide) : Contributor :=
  .organisation { name := c name h }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG17_1 : CTRRecord :=
  { id := c "g17_1_std"
    ctrSection := .g17 .g17_1
    creators := [mkOrg "Example Standards Council"]
    date := .published { year := 2022 }
    identifier := some (c "EX 9001-4:2022")
    title := { tokens := [.plainWord (c "Thermal"), .plainWord (c "testing"), .punct (c "."),
      .properNoun (c "Part"), .plainWord (c "four")] }
    url := some (u "https://example.org/s/9001")
    accessedDate := some { year := 2025, month := some 3, day := some 12 } }

theorem g17_1_standard_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format true .g17_1 recG17_1 none)) =
      [ (.plain, ch ["Example Standards Council (2022) "]),
        (.italic, ch ["EX 9001-4:2022: Thermal testing. Part four"]),
        (.plain, ch [". ", "Available at: https://example.org/s/9001 ", "(Accessed: 12 March 2025)."]) ] := rfl

private def recG17_2 : CTRRecord :=
  { id := c "g17_2_pat"
    ctrSection := .g17 .g17_2
    creators := [mkP "Okafor" "B.", mkP "Nilsen" "S.", mkP "Pinto" "R.", mkP "Dahl" "E."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Valve"), .plainWord (c "rig")] }
    publisher := some (c "ExPat")
    description := some (c "no.")
    identifier := some (c "P12")
    url := some (u "https://example.org/p12")
    accessedDate := some { year := 2025, month := some 4, day := some 8 } }

theorem g17_2_patent_etal_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format false .g17_2 recG17_2 none)) =
      [ (.plain, ch ["Okafor, B. "]),
        (.italic, ch ["et al."]),
        (.plain, ch [" (2024) "]),
        (.italic, ch ["Valve rig"]),
        (.plain, ch [". ExPat no. P12. Available at: https://example.org/p12 (Accessed: 8 April 2025)."]) ] := rfl

private def recG17_3 : CTRRecord :=
  { id := c "g17_3_data"
    ctrSection := .g17 .g17_3
    creators := [mkOrg "Lab"]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Salinity")] }
    doi := some (u "https://doi.org/10.5555/ex.1")
    accessedDate := some { year := 2025, month := some 5, day := some 2 } }

theorem g17_3_dataset_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format true .g17_3 recG17_3 none)) =
      [ (.plain, ch ["Lab (2023) 'Salinity'. Available at: https://doi.org/10.5555/ex.1 (Accessed: 2 May 2025)."]) ] := rfl

private def recG17_4 : CTRRecord :=
  { id := c "g17_4_rfc"
    ctrSection := .g17 .g17_4
    creators := [mkP "Kessler" "D."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Packet"), .plainWord (c "pacing"), .plainWord (c "profile"),
      .punct (c "("), .acronym (c "PPP"), .punct (c ")")] }
    identifier := some (c "RFC 99001")
    url := some (u "https://example.org/rfc/99001")
    accessedDate := some { year := 2025, month := some 5, day := some 14 } }

theorem g17_4_rfc_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format true .g17_4 recG17_4 none)) =
      [ (.plain, ch ["Kessler, D. (2023) "]),
        (.italic, ch ["Packet pacing profile (PPP)"]),
        (.plain, ch [". RFC 99001. Available at: https://example.org/rfc/99001 (Accessed: 14 May 2025)."]) ] := rfl

private def recG17_5 : CTRRecord :=
  { id := c "g17_5_eq"
    ctrSection := .g17 .g17_5
    creators := [mkP "Bauer" "M.", mkP "Cho" "H."]
    date := .published { year := 2021 }
    title := { tokens := [.plainWord (c "Boundary"), .plainWord (c "flux"), .plainWord (c "estimates")] }
    containerTitle := some { text := c "Journal of Applied Analysis" }
    volume := some (c "19")
    issue := some (c "3")
    locator := some (.numericRange 120 142)
    doi := some (u "https://doi.org/10.5555/example.jaa.2021.19") }

theorem g17_5_equation_journal_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format true .g17_5 recG17_5 none)) =
      [ (.plain, ch ["Bauer, M. and Cho, H. (2021) 'Boundary flux estimates', "]),
        (.italic, ch ["Journal of Applied Analysis"]),
        (.plain, ch [", 19(3), pp. 120–142. Available at: https://doi.org/10.5555/example.jaa.2021.19"]) ] := rfl

private def recG17_6 : CTRRecord :=
  { id := c "g17_6_graph"
    ctrSection := .g17 .g17_6
    creators := [mkP "Hollis" "R.", mkP "Tanner" "V."]
    date := .published { year := 2020 }
    title := { tokens := [.plainWord (c "Laboratory"), .plainWord (c "data"), .plainWord (c "methods")] }
    publisher := some (c "Harbour Academic Press")
    locator := some (.single 84) }

theorem g17_6_graph_book_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G17.format true .g17_6 recG17_6 none)) =
      [ (.plain, ch ["Hollis, R. and Tanner, V. (2020) "]),
        (.italic, ch ["Laboratory data methods"]),
        (.plain, ch [". Harbour Academic Press, p. 84, graph."]) ] := rfl

theorem g17_require_accessed_flags :
    (Sections.G17.requireAccessedForDoi .g17_1,
     Sections.G17.requireAccessedForDoi .g17_2,
     Sections.G17.requireAccessedForDoi .g17_3,
     Sections.G17.requireAccessedForDoi .g17_4,
     Sections.G17.requireAccessedForDoi .g17_5,
     Sections.G17.requireAccessedForDoi .g17_6) = (true, true, true, true, false, false) := rfl

end CampCite.CTR13.Proofs.G17Examples
