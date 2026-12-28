import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G10a_Parliament_Statutes

namespace CampCite.CTR13.Proofs.G10aExamples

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

private def accMay : PartialDate := { year := 2025, month := some 5, day := some 17 }

private def recG10_1_hc : CTRRecord :=
  { id := c "g10_1_hc"
    ctrSection := .g10 .g10_1
    creators := [mkOrg "Assembly. Lower Chamber"]
    date := .published { year := 2021 }
    title := { tokens := [.plainWord (c "Civic"), .plainWord (c "safety"), .plainWord (c "review")] }
    identifier := some (c "LC 2021-22 14")
    publisher := some (c "Official Press") }

theorem g10_1_commons_paper :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_1 recG10_1_hc none)) =
      [ (.plain, ch ["Assembly. Lower Chamber (2021) "]),
        (.italic, ch ["Civic safety review"]),
        (.plain, ch [". (LC 2021-22 14). Official Press."]) ] := rfl

private def recG10_1_hl : CTRRecord :=
  { id := c "g10_1_hl"
    ctrSection := .g10 .g10_1
    creators := [mkOrg "Assembly. Upper Chamber"]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Offshore"), .plainWord (c "wind"), .plainWord (c "inquiry")] }
    identifier := some (c "UC 2022-23 (9)")
    publisher := some (c "Official Press") }

theorem g10_1_lords_paper_double_parens :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_1 recG10_1_hl none)) =
      [ (.plain, ch ["Assembly. Upper Chamber (2022) "]),
        (.italic, ch ["Offshore wind inquiry"]),
        (.plain, ch [". (UC 2022-23 (9)). Official Press."]) ] := rfl

private def recG10_2 : CTRRecord :=
  { id := c "g10_2"
    ctrSection := .g10 .g10_2
    creators := [mkP "Doran" "S."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "How"), .plainWord (c "is"), .plainWord (c "grid"), .plainWord (c "battery"), .plainWord (c "policy"), .plainWord (c "changing"), .punct (c "?")] }
    series := some (c "Parliamentary Science Briefing")
    identifier := some (c "42")
    doi := some (u "https://doi.org/10.5555/example.psb.42") }

theorem g10_2_research_briefing_doi :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_2 recG10_2 none)) =
      [ (.plain, ch ["Doran, S. (2024) "]),
        (.italic, ch ["How is grid battery policy changing?"]),
        (.plain, ch [" (Parliamentary Science Briefing 42). Available at: https://doi.org/10.5555/example.psb.42"]) ] := rfl

private def recG10_3a : CTRRecord :=
  { id := c "g10_3a"
    ctrSection := .g10 .g10_3a
    creators := [mkP "Finch" "R."]
    date := .published { year := 2023, month := some 9, day := some 16 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "flood"), .plainWord (c "funding")] }
    containerTitle := some { text := c "Hansard: Lower Chamber debates" }
    volume := some (c "612")
    identifier := some (c "c.104")
    url := some (u "https://example.org/debates/45")
    accessedDate := some accMay }

theorem g10_3a_hansard_debate :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_3a recG10_3a none)) =
      [ (.plain, ch ["Finch, R. (2023) 'Coastal flood funding', "]),
        (.italic, ch ["Hansard: Lower Chamber debates"]),
        (.plain, ch [", 16 September, 612, c.104. Available at: https://example.org/debates/45 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_3b : CTRRecord :=
  { id := c "g10_3b"
    ctrSection := .g10 .g10_3b
    creators := [mkP "Nair" "P."]
    date := .published { year := 2024, month := some 5, day := some 9 }
    title := { tokens := [.plainWord (c "Grid"), .plainWord (c "connection"), .plainWord (c "queues")] }
    containerTitle := some { text := c "Parliament: written statements" }
    identifier := some (c "Statement UIN WS102")
    url := some (u "https://example.org/statements/ws102")
    accessedDate := some accMay }

theorem g10_3b_written_statement_db :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_3b recG10_3b none)) =
      [ (.plain, ch ["Nair, P. (2024) 'Grid connection queues', "]),
        (.italic, ch ["Parliament: written statements"]),
        (.plain, ch [", 9 May, Statement UIN WS102. Available at: https://example.org/statements/ws102 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_4 : CTRRecord :=
  { id := c "g10_4"
    ctrSection := .g10 .g10_4
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Clean"), .properNoun (c "Air"), .properNoun (c "Bill"), .punct (c "["), .acronym (c "UC"), .punct (c "]")] }
    venue := some (c "Parliament: Lords")
    identifier := some (c "Bill no. 9")
    url := some (u "https://example.org/b/9")
    accessedDate := some accMay }

theorem g10_4_lords_bill :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_4 recG10_4 none)) =
      [ (.italic, ch ["Clean Air Bill [UC]"]),
        (.plain, ch [" (2024). Parliament: Lords. ", "Bill no. 9. ", "Available at: https://example.org/b/9 ", "(Accessed: 17 May 2025)."]) ] := by decide

private def recG10_5 : CTRRecord :=
  { id := c "g10_5"
    ctrSection := .g10 .g10_5
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Harbour"), .properNoun (c "Safety"), .properNoun (c "Act"), .properNoun (c "2024")] }
    identifier := some (c "c. 7")
    url := some (u "https://example.org/acts/2024/7")
    accessedDate := some accMay }

theorem g10_5_uk_statute :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_5 recG10_5 none)) =
      [ (.italic, ch ["Harbour Safety Act 2024, c. 7"]),
        (.plain, ch [". Available at: https://example.org/acts/2024/7 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_6 : CTRRecord :=
  { id := c "g10_6"
    ctrSection := .g10 .g10_6
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "Port"), .properNoun (c "Fees"), .properNoun (c "Order"), .properNoun (c "2024")] }
    identifier := some (c "SI 2024/301")
    url := some (u "https://example.org/si/2024/301")
    accessedDate := some accMay }

theorem g10_6_statutory_instrument :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_6 recG10_6 none)) =
      [ (.italic, ch ["Port Fees Order 2024"]),
        (.plain, ch [" (SI 2024/301). Available at: https://example.org/si/2024/301 (Accessed: 17 May 2025)."]) ] := rfl

private def mkDevolved (id s : String) (sub : G10Sub) (num : Option String)
    (hid : isCleanChars id.toList = true := by decide)
    (hs : isCleanChars s.toList = true := by decide) : CTRRecord :=
  { id := c id hid
    ctrSection := .g10 sub
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c s hs)] }
    identifier := num.map (fun n => match CleanText.ofString? n with | some t => t | none => c "id")
    url := some (u "https://example.org/legislation/demo")
    accessedDate := some accMay }

theorem g10_7a_scottish_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_7a
      (mkDevolved "g10_7a" "Waterways (Northland) Act 2024" .g10_7a (some "asp 5")) none)) =
      [ (.italic, ch ["Waterways (Northland) Act 2024"]),
        (.plain, ch [" (asp 5). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_7b_scottish_si :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_7b
      (mkDevolved "g10_7b" "Transit Grants (Northland) Regulations 2024" .g10_7b (some "SSI 2024/88")) none)) =
      [ (.italic, ch ["Transit Grants (Northland) Regulations 2024"]),
        (.plain, ch [" (SSI 2024/88). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_8_ni_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_8
      (mkDevolved "g10_8" "Civic Budget Act (Westisle) 2024" .g10_8 none) none)) =
      [ (.italic, ch ["Civic Budget Act (Westisle) 2024"]),
        (.plain, ch [". Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_8a_ni_statutory_rule :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_8a
      (mkDevolved "g10_8a" "Air Quality Regulations (Westisle) 2024" .g10_8a (some "SR 2024/41")) none)) =
      [ (.italic, ch ["Air Quality Regulations (Westisle) 2024"]),
        (.plain, ch [" (SR 2024/41). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_9a_wales_measure :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_9a
      (mkDevolved "g10_9a" "Clinic Access (Cymra) Measure 2008" .g10_9a (some "nawm 3")) none)) =
      [ (.italic, ch ["Clinic Access (Cymra) Measure 2008"]),
        (.plain, ch [" (nawm 3). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_9b_wales_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_9b
      (mkDevolved "g10_9b" "Statute Drafting (Cymra) Act 2019" .g10_9b (some "anaw 2")) none)) =
      [ (.italic, ch ["Statute Drafting (Cymra) Act 2019"]),
        (.plain, ch [" (anaw 2). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_9c_senedd_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_9c
      (mkDevolved "g10_9c" "Care Quality (Cymra) Act 2021" .g10_9c (some "asc 4")) none)) =
      [ (.italic, ch ["Care Quality (Cymra) Act 2021"]),
        (.plain, ch [" (asc 4). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

theorem g10_9d_wales_si :
    runsSpec (FormatCommon.renderSegments (Sections.G10a.format true .g10_9d
      (mkDevolved "g10_9d" "School Support (Cymra) Regulations 2022" .g10_9d (some "SI 2022/105, W. 33")) none)) =
      [ (.italic, ch ["School Support (Cymra) Regulations 2022"]),
        (.plain, ch [" (SI 2022/105, W. 33). Available at: https://example.org/legislation/demo (Accessed: 17 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G10aExamples
