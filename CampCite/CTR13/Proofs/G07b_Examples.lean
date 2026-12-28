import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G07b_MOOCs_Boards

namespace CampCite.CTR13.Proofs.G07bExamples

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

-- G7.6 Learning support materials
private def recG7_6 : CTRRecord :=
  { id := c "g7_6_support"
    ctrSection := .g07 .g7_6
    creators := [.organisation { name := c "Northbridge University, Study Skills Team" }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Citation"), .plainWord (c "self-check")] }
    containerTitle := some { text := c "SkillsHub: academic writing" }
    url := some (u "https://example.org/vle/skillshub")
    accessedDate := some { year := 2024, month := some 5, day := some 18 } }

theorem g7_6_support_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07b.format true .g7_6 recG7_6 none)) =
      [ (.plain, ch ["Northbridge University, Study Skills Team (2024) 'Citation self-check', "]),
        (.italic, ch ["SkillsHub: academic writing"]),
        (.plain, ch [". Available at: https://example.org/vle/skillshub (Accessed: 18 May 2024)."]) ] := rfl

-- G7.7 Journal article accessed via VLE (delegates to G2.1)
private def recG7_7 : CTRRecord :=
  { id := c "g7_7_vle_art"
    ctrSection := .g07 .g7_7
    creators := [mkP "Chen" "L."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "forecasts")] }
    containerTitle := some { text := c "Marine Systems" }
    volume := some (c "5")
    issue := some (c "2")
    locator := some (.numericRange 10 22)
    doi := some (u "https://doi.org/10.5555/example.ms.2024.10") }

theorem g7_7_vle_article_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07b.format true .g7_7 recG7_7 none)) =
      [ (.plain, ch ["Chen, L. (2024) 'Tidal forecasts', "]),
        (.italic, ch ["Marine Systems"]),
        (.plain, ch [", 5(2), pp. 10–22. Available at: https://doi.org/10.5555/example.ms.2024.10"]) ] := rfl

-- G7.8 Book extract digitised for VLE (delegates to G1.6)
private def recG7_8 : CTRRecord :=
  { id := c "g7_8_extract"
    ctrSection := .g07 .g7_8
    creators := [mkP "Patel" "R."]
    editors := [mkP "Kerr" "M." .editor]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "energy")] }
    containerTitle := some { text := c "Coastal engineering handbook" }
    publisher := some (c "Tide Press")
    locator := some (.numericRange 30 52) }

theorem g7_8_book_extract_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07b.format true .g7_8 recG7_8 none)) =
      [ (.plain, ch ["Patel, R. (2022) 'Wave energy', in M. Kerr (ed.), "]),
        (.italic, ch ["Coastal engineering handbook"]),
        (.plain, ch [". Tide Press, pp. 30–52."]) ] := rfl

-- G7.9 Course discussion board message
private def recG7_9 : CTRRecord :=
  { id := c "g7_9_board"
    ctrSection := .g07 .g7_9
    creators := [mkP "Vance" "E."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Essay"), .plainWord (c "submission"), .plainWord (c "tips")] }
    collectionName := some (c "Weekly questions forum")
    containerTitle := some { text := c "SOC202: Social Policy" }
    url := some (u "https://example.org/vle/soc202")
    accessedDate := some { year := 2024, month := some 1, day := some 14 } }

theorem g7_9_board_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07b.format true .g7_9 recG7_9 none)) =
      [ (.plain, ch ["Vance, E. (2024) 'Essay submission tips', "]),
        (.italic, ch ["Weekly questions forum"]),
        (.plain, ch [", in "]),
        (.italic, ch ["SOC202: Social Policy"]),
        (.plain, ch [". Available at: https://example.org/vle/soc202 (Accessed: 14 January 2024)."]) ] := rfl

-- G7.10 MOOC
private def recG7_10 : CTRRecord :=
  { id := c "g7_10_mooc"
    ctrSection := .g07 .g7_10
    creators := [.organisation { name := c "Westford University" }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Data"), .plainWord (c "literacy"), .plainWord (c "foundations")] }
    url := some (u "https://example.org/mooc/data-literacy")
    accessedDate := some { year := 2024, month := some 6, day := some 10 } }

theorem g7_10_mooc_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07b.format true .g7_10 recG7_10 none)) =
      [ (.plain, ch ["Westford University (2024) "]),
        (.italic, ch ["Data literacy foundations"]),
        (.plain, ch [" [MOOC]. Available at: https://example.org/mooc/data-literacy (Accessed: 10 June 2024)."]) ] := rfl

end CampCite.CTR13.Proofs.G07bExamples
