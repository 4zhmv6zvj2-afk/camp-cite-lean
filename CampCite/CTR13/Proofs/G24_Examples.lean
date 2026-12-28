import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G24_Websites_Blogs_Wikis

namespace CampCite.CTR13.Proofs.G24Examples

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

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG24_1 : CTRRecord :=
  { id := c "g24_1_web"
    ctrSection := .g24 .g24_1
    creators := [mkP "Vance" "E."]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Fieldwork"), .plainWord (c "notes")]
    url := some (u "https://example.org/notes")
    accessedDate := some { year := 2025, month := some 5, day := some 1 } }

theorem g24_1_individual_website_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_1 recG24_1 none)) =
      [ (.plain, ch ["Vance, E. (2024) "]),
        (.italic, ch ["Fieldwork notes"]),
        (.plain, ch [". Available at: https://example.org/notes (Accessed: 1 May 2025)."]) ] := rfl

private def recG24_2 : CTRRecord :=
  { id := c "g24_2_org"
    ctrSection := .g24 .g24_2
    creators := [.organisation { name := c "Coastal Research Trust" }]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Water"), .plainWord (c "quality"), .plainWord (c "guidance")]
    url := some (u "https://example.org/guidance/water")
    accessedDate := some { year := 2025, month := some 5, day := some 2 } }

theorem g24_2_org_website_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_2 recG24_2 none)) =
      [ (.plain, ch ["Coastal Research Trust (2024) "]),
        (.italic, ch ["Water quality guidance"]),
        (.plain, ch [". Available at: https://example.org/guidance/water (Accessed: 2 May 2025)."]) ] := rfl

private def recG24_3 : CTRRecord :=
  { id := c "g24_3_noauth"
    ctrSection := .g24 .g24_3
    date := .published { year := 2001, endYear := some 2024 }
    title := wt [.plainWord (c "Regional"), .plainWord (c "stone"), .plainWord (c "bridges")]
    url := some (u "https://example.org/bridges")
    accessedDate := some { year := 2025, month := some 5, day := some 3 } }

theorem g24_3_no_author_website_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_3 recG24_3 none)) =
      [ (.italic, ch ["Regional stone bridges"]),
        (.plain, ch [" (2001–2024) Available at: https://example.org/bridges (Accessed: 3 May 2025)."]) ] := rfl

private def recG24_4 : CTRRecord :=
  { id := c "g24_4_nodate"
    ctrSection := .g24 .g24_4
    creators := [.organisation { name := c "Northbridge Atlas" }]
    date := .noDate
    title := wt [.plainWord (c "Open"), .plainWord (c "mapping"), .plainWord (c "standards")]
    url := some (u "https://example.org/standards")
    accessedDate := some { year := 2025, month := some 5, day := some 4 } }

theorem g24_4_no_date_website_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_4 recG24_4 none)) =
      [ (.plain, ch ["Northbridge Atlas (no date) "]),
        (.italic, ch ["Open mapping standards"]),
        (.plain, ch [". Available at: https://example.org/standards (Accessed: 4 May 2025)."]) ] := rfl

private def recG24_5 : CTRRecord :=
  { id := c "g24_5_bare"
    ctrSection := .g24 .g24_5
    date := .published { year := 2024 }
    url := some (u "http://example.org/archive")
    accessedDate := some { year := 2025, month := some 5, day := some 5 } }

theorem g24_5_bare_url_website_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_5 recG24_5 none)) =
      [ (.plain, ch ["http://example.org/archive (2024) (Accessed: 5 May 2025)."]) ] := rfl

private def recG24_6 : CTRRecord :=
  { id := c "g24_6_blog"
    ctrSection := .g24 .g24_6
    creators := [mkP "Diaz" "P."]
    date := .published { year := 2024, month := some 1, day := some 19 }
    title := wt [.plainWord (c "How"), .plainWord (c "do"), .plainWord (c "buoys"), .plainWord (c "stay"), .plainWord (c "upright"), .punct (c "?")]
    containerTitle := some { text := c "Harbour engineering blog" }
    url := some (u "https://example.org/blog/buoys")
    accessedDate := some { year := 2025, month := some 5, day := some 6 } }

theorem g24_6_blog_post_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_6 recG24_6 none)) =
      [ (.plain, ch ["Diaz, P. (2024) 'How do buoys stay upright?', "]),
        (.italic, ch ["Harbour engineering blog"]),
        (.plain, ch [", 19 January. Available at: https://example.org/blog/buoys (Accessed: 6 May 2025)."]) ] := rfl

private def recG24_7 : CTRRecord :=
  { id := c "g24_7_wiki"
    ctrSection := .g24 .g24_7
    date := .published { year := 2024 }
    title := wt [.properNoun (c "Northbridge"), .properNoun (c "Dock")]
    containerTitle := some { text := c "Maritime Wiki" }
    url := some (u "https://example.org/wiki/Northbridge_Dock")
    accessedDate := some { year := 2025, month := some 5, day := some 7 } }

theorem g24_7_wiki_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G24.format true .g24_7 recG24_7 none)) =
      [ (.plain, ch ["'Northbridge Dock' (2024) "]),
        (.italic, ch ["Maritime Wiki"]),
        (.plain, ch [". Available at: https://example.org/wiki/Northbridge_Dock (Accessed: 7 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G24Examples
