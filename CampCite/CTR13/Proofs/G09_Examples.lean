import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G09_Reports

namespace CampCite.CTR13.Proofs.G09Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def mkOrg (n : String) (h : isCleanChars n.toList = true := by decide) : Contributor :=
  .organisation { name := c n h }

private def mkP (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2 }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG9_1_country : CTRRecord :=
  { id := c "g9_1_c"
    ctrSection := .g09 .g9_1
    creators := [mkOrg "Department of Coastal Affairs"]
    jurisdiction := some (c "UK")
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Marine"), .plainWord (c "planning"), .plainWord (c "framework")] }
    url := some (u "https://example.org/gov/marine-plan")
    accessedDate := some { year := 2025, month := some 3, day := some 4 } }

theorem g9_1_gov_report_with_country :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_1 recG9_1_country none)) =
      [ (.plain, ch ["Department of Coastal Affairs (UK) (2023) "]),
        (.italic, ch ["Marine planning framework"]),
        (.plain, ch [". Available at: https://example.org/gov/marine-plan (Accessed: 4 March 2025)."]) ] := rfl

private def recG9_1_plain : CTRRecord :=
  { id := c "g9_1_p"
    ctrSection := .g09 .g9_1
    creators := [mkOrg "Office for Transit Metrics"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Regional"), .plainWord (c "rail"), .plainWord (c "summary")] }
    identifier := some (c "TR-2024-09")
    publisher := some (c "Public Stationery Office") }

theorem g9_1_gov_report_plain :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_1 recG9_1_plain none)) =
      [ (.plain, ch ["Office for Transit Metrics (2024) "]),
        (.italic, ch ["Regional rail summary"]),
        (.plain, ch [". TR-2024-09. Public Stationery Office."]) ] := rfl

private def recG9_2 : CTRRecord :=
  { id := c "g9_2"
    ctrSection := .g09 .g9_2
    creators := [mkOrg "Global Hydrology Board"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "State"), .plainWord (c "of"), .plainWord (c "river"), .plainWord (c "basins")] }
    identifier := some (c "GHB-No 412")
    url := some (u "https://example.org/ghb/412")
    accessedDate := some { year := 2025, month := some 5, day := some 12 } }

theorem g9_2_intl_org_report :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_2 recG9_2 none)) =
      [ (.plain, ch ["Global Hydrology Board (2024) "]),
        (.italic, ch ["State of river basins"]),
        (.plain, ch [". GHB-No 412. Available at: https://example.org/ghb/412 (Accessed: 12 May 2025)."]) ] := rfl

private def recG9_3 : CTRRecord :=
  { id := c "g9_3"
    ctrSection := .g09 .g9_3
    creators := [mkP "Bauer" "K.", mkP "Okafor" "T."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Grid"), .plainWord (c "storage"), .plainWord (c "incentives")] }
    series := some (c "Energy Working Paper 18")
    publisher := some (c "Northbridge Press")
    doi := some (u "https://doi.org/10.5555/example.18") }

theorem g9_3_working_paper_doi :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_3 recG9_3 none)) =
      [ (.plain, ch ["Bauer, K. and Okafor, T. (2023) "]),
        (.italic, ch ["Grid storage incentives"]),
        (.plain, ch [". Energy Working Paper 18. Northbridge Press. Available at: https://doi.org/10.5555/example.18"]) ] := rfl

private def recG9_4 : CTRRecord :=
  { id := c "g9_4"
    ctrSection := .g09 .g9_4
    creators := [mkOrg "Meridian Rail plc"]
    date := .published { year := 2024, month := some 5, day := some 14 }
    title := { tokens := [.plainWord (c "Annual"), .plainWord (c "shareholder"), .plainWord (c "briefing")] }
    url := some (u "https://example.org/meridian/agm-2024")
    accessedDate := some { year := 2025, month := some 6, day := some 1 } }

theorem g9_4_company_meeting_report :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_4 recG9_4 none)) =
      [ (.plain, ch ["Meridian Rail plc (2024) "]),
        (.italic, ch ["Annual shareholder briefing"]),
        (.plain, ch [". 14 May. Available at: https://example.org/meridian/agm-2024 (Accessed: 1 June 2025)."]) ] := rfl

private def recG9_5 : CTRRecord :=
  { id := c "g9_5"
    ctrSection := .g09 .g9_5
    creators := [mkOrg "Alder Market Insights"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Electric"), .plainWord (c "bicycles"), .punct (c "–"), .acronym (c "UK")] }
    url := some (u "https://example.org/alder/ebikes-2024")
    accessedDate := some { year := 2025, month := some 2, day := some 8 } }

theorem g9_5_market_research_report :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_5 recG9_5 none)) =
      [ (.plain, ch ["Alder Market Insights (2024) "]),
        (.italic, ch ["Electric bicycles – UK"]),
        (.plain, ch [". Available at: https://example.org/alder/ebikes-2024 (Accessed: 8 February 2025)."]) ] := rfl

private def recG9_6 : CTRRecord :=
  { id := c "g9_6"
    ctrSection := .g09 .g9_6
    creators := [mkOrg "Harbour Data Group"]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Solent"), .properNoun (c "Logistics"), .plainWord (c "company"), .plainWord (c "report")] }
    url := some (u "https://example.org/harbour/solent-2024")
    accessedDate := some { year := 2025, month := some 2, day := some 9 } }

theorem g9_6_financial_online_report :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_6 recG9_6 none)) =
      [ (.plain, ch ["Harbour Data Group (2024) "]),
        (.italic, ch ["Solent Logistics company report"]),
        (.plain, ch [". Available at: https://example.org/harbour/solent-2024 (Accessed: 9 February 2025)."]) ] := rfl

private def recG9_7 : CTRRecord :=
  { id := c "g9_7"
    ctrSection := .g09 .g9_7
    creators := [mkOrg "Quarry Terminal"]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Kestrel"), .properNoun (c "Energy"), .plainWord (c "share"), .plainWord (c "prices")] }
    collectionName := some (c "Quarry Workspace")
    accessedDate := some { year := 2025, month := some 4, day := some 5 } }

theorem g9_7_terminal_database_report :
    runsSpec (FormatCommon.renderSegments (Sections.G09.format true .g9_7 recG9_7 none)) =
      [ (.plain, ch ["Quarry Terminal (2024) "]),
        (.italic, ch ["Kestrel Energy share prices"]),
        (.plain, ch [". Available at: "]),
        (.italic, ch ["Quarry Workspace"]),
        (.plain, ch [" (Accessed: 5 April 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G09Examples
