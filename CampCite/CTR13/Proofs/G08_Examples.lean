import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G08_Repositories

namespace CampCite.CTR13.Proofs.G08Examples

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

-- G8.1 Book or report in digital repository
private def recG8_1 : CTRRecord :=
  { id := c "g8_1_rep"
    ctrSection := .g08 .g8_1
    creators := [mkP "Shaw" "P."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Regional"), .plainWord (c "water"), .plainWord (c "outlook")] }
    formatTag := some (c "Case report")
    url := some (u "https://example.org/repo/output/101")
    accessedDate := some { year := 2024, month := some 5, day := some 9 } }

theorem g8_1_repo_report_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_1 recG8_1 none)) =
      [ (.plain, ch ["Shaw, P. (2023) "]),
        (.italic, ch ["Regional water outlook"]),
        (.plain, ch [" [Case report]. Available at: https://example.org/repo/output/101 (Accessed: 9 May 2024)."]) ] := rfl

-- G8.2 Book chapter in digital repository
private def recG8_2 : CTRRecord :=
  { id := c "g8_2_ch"
    ctrSection := .g08 .g8_2
    creators := [mkP "Boyd" "M.", mkP "Nuri" "C."]
    editors := [mkP "Alam" "T." .editor, mkP "Cho" "S." .editor]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Open"), .plainWord (c "archiving")] }
    containerTitle := some { text := c "Data stewardship surveys" }
    formatTag := some (c "Open access version")
    url := some (u "https://example.org/repo/chapters/202")
    accessedDate := some { year := 2024, month := some 5, day := some 21 } }

theorem g8_2_repo_chapter_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_2 recG8_2 none)) =
      [ (.plain, ch ["Boyd, M. and Nuri, C. (2022) 'Open archiving', in T. Alam and S. Cho (eds), "]),
        (.italic, ch ["Data stewardship surveys"]),
        (.plain, ch [" [Open access version]. Available at: https://example.org/repo/chapters/202 (Accessed: 21 May 2024)."]) ] := rfl

-- G8.3 Conference paper in digital repository
private def recG8_3 : CTRRecord :=
  { id := c "g8_3_conf"
    ctrSection := .g08 .g8_3
    creators := [mkP "Karim" "A.", mkP "Luo" "H."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Low-power"), .plainWord (c "buoy"), .plainWord (c "mesh")] }
    containerTitle := some { text := c "Telemetry Symposium" }
    venue := some (c "Oslo")
    eventDate := some (c "18 June")
    formatTag := some (c "Accepted")
    url := some (u "https://example.org/r3")
    accessedDate := some { year := 2024, month := some 6, day := some 2 } }

theorem g8_3_repo_conf_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_3 recG8_3 none)) =
      [ (.plain, ch ["Karim, A. and Luo, H. (2023) 'Low-power buoy mesh', "]),
        (.italic, ch ["Telemetry Symposium"]),
        (.plain, ch [", Oslo, 18 June [Accepted]. Available at: https://example.org/r3 (Accessed: 2 June 2024)."]) ] := rfl

-- G8.4 Articles in digital repositories (all 3 variants)
private def recG8_4_prepub : CTRRecord :=
  { id := c "g8_4_prepub"
    ctrSection := .g08 .g8_4
    creators := [mkP "Lin" "Y.", mkP "Sato" "Q."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Routing"), .plainWord (c "under"), .plainWord (c "delay")] }
    containerTitle := some { text := c "Journal of Network Design" }
    formatTag := some (c "Peer-reviewed accepted version")
    url := some (u "https://example.org/repo/art/404")
    accessedDate := some { year := 2024, month := some 5, day := some 10 } }

theorem g8_4_prepub_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_4 recG8_4_prepub none)) =
      [ (.plain, ch ["Lin, Y. and Sato, Q. (2024) 'Routing under delay'. To be published in "]),
        (.italic, ch ["Journal of Network Design"]),
        (.plain, ch [" [Peer-reviewed accepted version]. Available at: https://example.org/repo/art/404 (Accessed: 10 May 2024)."]) ] := rfl

private def recG8_4_repo_only : CTRRecord :=
  { id := c "g8_4_only"
    ctrSection := .g08 .g8_4
    creators := [mkP "Bell" "C."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Mesh"), .plainWord (c "notes")] }
    formatTag := some (c "v1")
    doi := some (u "https://doi.org/10.5555/example.r1") }

theorem g8_4_repo_only_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_4 recG8_4_repo_only none)) =
      [ (.plain, ch ["Bell, C. (2024) 'Mesh notes' [v1]. Available at: https://doi.org/10.5555/example.r1"]) ] := rfl

private def recG8_4_published : CTRRecord :=
  { id := c "g8_4_pub"
    ctrSection := .g08 .g8_4
    creators := [mkP "Rao" "N.", mkP "Kim" "R."]
    date := .published { year := 2021 }
    title := { tokens := [.plainWord (c "Skills"), .plainWord (c "alignment"), .plainWord (c "study")] }
    containerTitle := some { text := c "Journal of Systems Research" }
    volume := some (c "21")
    issue := some (c "3")
    locator := some (.numericRange 105 119)
    formatTag := some (c "Author's final manuscript")
    url := some (u "https://example.org/repo/art/505")
    accessedDate := some { year := 2024, month := some 5, day := some 31 } }

theorem g8_4_subsequently_published_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G08.format true .g8_4 recG8_4_published none)) =
      [ (.plain, ch ["Rao, N. and Kim, R. (2021) 'Skills alignment study' [Author's final manuscript]. Published in "]),
        (.italic, ch ["Journal of Systems Research"]),
        (.plain, ch [", 21(3), pp. 105–119. Available at: https://example.org/repo/art/505 (Accessed: 31 May 2024)."]) ] := rfl

end CampCite.CTR13.Proofs.G08Examples
