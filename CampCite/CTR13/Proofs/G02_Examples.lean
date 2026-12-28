import CampCite.CTR13.Plan

namespace CampCite.CTR13.Proofs.G02Examples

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

-- G2.1 Journal article (4 authors, print, all authors listed in References, italic et al. in text)
private def recG2_1_four : CTRRecord :=
  { id := c "g2_1_four"
    ctrSection := .g02 .g2_1
    creators := [mkP "Kowalski" "M.", mkP "Patel" "R.", mkP "Sato" "K.", mkP "Nkosi" "T."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Reflective"), .plainWord (c "fieldwork"),
      .plainWord (c "in"), .acronym (c "GIS"), .plainWord (c "courses")] }
    containerTitle := some { text := c "Journal of Spatial Pedagogy" }
    volume := some (c "14")
    issue := some (c "2")
    locator := some (.numericRange 210 228) }

theorem g2_1_four_reference_all :
    runsSpec (renderReference true recG2_1_four none) =
      [ (.plain, ch ["Kowalski, M., Patel, R., Sato, K. and Nkosi, T. (2023) ", "'Reflective fieldwork in GIS courses', "]),
        (.italic, ch ["Journal of Spatial Pedagogy"]),
        (.plain, ch [", 14(2), pp. 210–228."]) ] := rfl

theorem g2_1_four_reference_etal :
    runsSpec (renderReference false recG2_1_four none) =
      [ (.plain, ch ["Kowalski, M. "]),
        (.italic, ch ["et al."]),
        (.plain, ch [" (2023) 'Reflective fieldwork in GIS courses', "]),
        (.italic, ch ["Journal of Spatial Pedagogy"]),
        (.plain, ch [", 14(2), pp. 210–228."]) ] := rfl

-- G2.1 Online journal with DOI (no trailing dot, no Accessed date required)
private def recG2_1_doi : CTRRecord :=
  { id := c "g2_1_doi"
    ctrSection := .g02 .g2_1
    creators := [mkP "Chen" "L.", mkP "Vance" "E."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "energy"), .plainWord (c "forecasts")] }
    containerTitle := some { text := c "Renewable Marine Systems" }
    volume := some (c "8")
    issue := some (c "4")
    locator := some (.numericRange 44 59)
    doi := some (u "https://doi.org/10.5555/example.rms.2024.44") }

theorem g2_1_doi_reference :
    runsSpec (renderReference true recG2_1_doi none) =
      [ (.plain, ch ["Chen, L. and Vance, E. (2024) ", "'Tidal energy forecasts', "]),
        (.italic, ch ["Renewable Marine Systems"]),
        (.plain, ch [", 8(4), pp. 44–59. ", "Available at: https://doi.org/10.5555/example.rms.2024.44"]) ] := rfl

-- G2.1 Online journal with article number + URL + Accessed date
private def recG2_1_article_num : CTRRecord :=
  { id := c "g2_1_artnum"
    ctrSection := .g02 .g2_1
    creators := [mkP "Lindqvist" "A."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Acoustic"), .plainWord (c "tagging"), .plainWord (c "of"), .plainWord (c "cod")] }
    containerTitle := some { text := c "Frontiers in Marine Telemetry" }
    volume := some (c "11")
    locator := some (.articleNumber (c "1042"))
    url := some (u "https://example.org/fmt/1042")
    accessedDate := some { year := 2025, month := some 6, day := some 3 } }

theorem g2_1_article_num_reference :
    runsSpec (renderReference true recG2_1_article_num none) =
      [ (.plain, ch ["Lindqvist, A. (2024) 'Acoustic tagging of cod', "]),
        (.italic, ch ["Frontiers in Marine Telemetry"]),
        (.plain, ch [", 11, article 1042. ", "Available at: https://example.org/fmt/1042 ", "(Accessed: 3 June 2025)."]) ] := rfl

-- G2.2 Advance online / in press article (requires Accessed date even with DOI)
private def recG2_2_in_press : CTRRecord :=
  { id := c "g2_2_press"
    ctrSection := .g02 .g2_2
    creators := [mkP "Al-Mansoor" "N."]
    date := .inPress
    title := { tokens := [.plainWord (c "Autonomous"), .plainWord (c "buoy"), .plainWord (c "routing")] }
    containerTitle := some { text := c "Ocean Robotics Review" }
    doi := some (u "https://doi.org/10.5555/example.orr.2025.01")
    accessedDate := some { year := 2025, month := some 4, day := some 19 } }

theorem g2_2_in_press_reference :
    runsSpec (renderReference true recG2_2_in_press none) =
      [ (.plain, ch ["Al-Mansoor, N. (in press) 'Autonomous buoy routing', "]),
        (.italic, ch ["Ocean Robotics Review"]),
        (.plain, ch [" (in press). ", "Available at: https://doi.org/10.5555/example.orr.2025.01 ", "(Accessed: 19 April 2025)."]) ] := rfl

-- G2.2 Advance online with year (pre-proof)
private def recG2_2_preproof : CTRRecord :=
  { id := c "g2_2_preproof"
    ctrSection := .g02 .g2_2
    creators := [mkP "Diaz" "P."]
    date := .advanceOnline { year := 2025 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "sensor"), .plainWord (c "calibration")] }
    containerTitle := some { text := c "Coastal Instrumentation" }
    formatTag := some (c "pre-proof")
    doi := some (u "https://doi.org/10.5555/example.ci.2025.09")
    accessedDate := some { year := 2025, month := some 5, day := some 1 } }

theorem g2_2_preproof_reference :
    runsSpec (renderReference true recG2_2_preproof none) =
      [ (.plain, ch ["Diaz, P. (2025) 'Wave sensor calibration', "]),
        (.italic, ch ["Coastal Instrumentation"]),
        (.plain, ch [" (pre-proof). ", "Available at: https://doi.org/10.5555/example.ci.2025.09 ", "(Accessed: 1 May 2025)."]) ] := rfl

-- Document-level Section E & F integration test
private def recSmithJ1 : CTRRecord :=
  { id := c "smith_j_alpha"
    ctrSection := .g01 .g1_1
    creators := [mkP "Smith" "J."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Alpha"), .plainWord (c "currents")] }
    publisher := some (c "Tide Press") }

private def recSmithJ2 : CTRRecord :=
  { id := c "smith_j_beta"
    ctrSection := .g01 .g1_1
    creators := [mkP "Smith" "J."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Beta"), .plainWord (c "currents")] }
    publisher := some (c "Tide Press") }

private def recSmithA : CTRRecord :=
  { id := c "smith_a"
    ctrSection := .g01 .g1_1
    creators := [mkP "Smith" "A."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "sediments")] }
    publisher := some (c "Tide Press") }

private def recPrimaryOld : CTRRecord :=
  { id := c "old_primary"
    ctrSection := .g01 .g1_1
    creators := [mkP "Grant" "H."]
    date := .published { year := 1988 }
    title := { tokens := [.plainWord (c "Early"), .plainWord (c "wave"), .plainWord (c "notes")] }
    publisher := some (c "Harbour Press")
    inTextOnly := true }

private def recForthcoming : CTRRecord :=
  { id := c "forth_1"
    ctrSection := .g01 .g1_1
    creators := [mkP "Zed" "Q."]
    date := .forthcoming
    title := { tokens := [.plainWord (c "Future"), .plainWord (c "ports")] }
    publisher := some (c "Tide Press") }

private def recNoDate : CTRRecord :=
  { id := c "nodate_1"
    ctrSection := .g01 .g1_1
    creators := [mkP "Zed" "Q."]
    date := .noDate
    title := { tokens := [.plainWord (c "Undated"), .plainWord (c "charts")] }
    publisher := some (c "Tide Press") }

private def sampleDoc : CitationDocument :=
  { records := [recSmithJ2, recSmithA, recSmithJ1, recPrimaryOld, recG2_1_four, recForthcoming, recNoDate]
    clusters :=
      [ { id := c "c_disambig"
          mode := .parenthetical
          items :=
            [ { recordId := c "smith_a" },
              { recordId := c "smith_j_alpha" },
              { recordId := c "smith_j_beta" } ] },
        { id := c "c_cluster"
          mode := .parenthetical
          items :=
            [ { recordId := c "smith_a" },
              { recordId := c "g2_1_four", locator := some (.numericRange 212 214) } ] },
        { id := c "c_cited_in"
          mode := .narrative
          items :=
            [ { recordId := c "old_primary"
                secondaryOf := some (c "smith_j_beta")
                locator := some (.single 19) } ] },
        { id := c "c_suppress"
          mode := .parenthetical
          items :=
            [ { recordId := c "smith_j_alpha"
                suppressAuthor := true
                locator := some (.para 4 (some 6)) } ] } ] }

theorem sampleDoc_verdict_ready :
    (planDocument sampleDoc).verdict = .ready := rfl

theorem sampleDoc_disambig_cluster :
    ((planDocument sampleDoc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(A. Smith, 2024; ", "J. Smith, 2024a; ", "J. Smith, 2024b)"]) := rfl

theorem sampleDoc_multi_cluster_chronological :
    ((planDocument sampleDoc).renderedClusters.drop 1 |>.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Kowalski et al., 2023, pp. 212–214; ", "A. Smith, 2024)"]) := rfl

theorem sampleDoc_secondary_inherits_suffix :
    ((planDocument sampleDoc).renderedClusters.drop 2 |>.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["Grant (1988, cited in ", "J. Smith, 2024b, p. 19)"]) := rfl

theorem sampleDoc_suppress_author_para :
    ((planDocument sampleDoc).renderedClusters.drop 3 |>.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(2024a, paras. 4–6)"]) := rfl

theorem sampleDoc_bibliography_excludes_inTextOnly :
    ((planDocument sampleDoc).bibliography.any (fun e => e.recordId.chars == "old_primary".toList)) = false := rfl

theorem sampleDoc_bibliography_count :
    (planDocument sampleDoc).bibliography.length = 6 := rfl

-- CTR 13th E.same_year_same_author (PDF p. 56): first-cited-in-text assigns 'a' even when title sorts later.
private def firstCitedDoc : CitationDocument :=
  { records := [recSmithJ1, recSmithJ2]
    clusters :=
      [ { id := c "c_first", mode := .parenthetical, items := [{ recordId := c "smith_j_beta" }] },
        { id := c "c_second", mode := .parenthetical, items := [{ recordId := c "smith_j_alpha" }] } ] }

theorem firstCitedDoc_beta_gets_a :
    ((planDocument firstCitedDoc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Smith, 2024a)"]) := rfl

theorem firstCitedDoc_alpha_gets_b :
    ((planDocument firstCitedDoc).renderedClusters.drop 1 |>.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Smith, 2024b)"]) := rfl

theorem firstCitedDoc_bibliography_orders_a_before_b :
    (planDocument firstCitedDoc).bibliography.map (fun e => e.recordId) =
      [c "smith_j_beta", c "smith_j_alpha"] := rfl

-- G2.3 Abstract of journal article (delegates to G2.1)
private def recG2_3_abstract : CTRRecord :=
  { id := c "g2_3_abs"
    ctrSection := .g02 .g2_3
    creators := [mkP "Bhatia" "S.", mkP "Osei" "D."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Soil"), .plainWord (c "moisture"), .plainWord (c "trends")] }
    containerTitle := some { text := c "Journal of Dryland Ecology" }
    volume := some (c "9")
    issue := some (c "1")
    locator := some (.single 18) }

theorem g2_3_abstract_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_3 recG2_3_abstract none)) =
      [ (.plain, ch ["Bhatia, S. and Osei, D. (2024) 'Soil moisture trends', "]),
        (.italic, ch ["Journal of Dryland Ecology"]),
        (.plain, ch [", 9(1), p. 18."]) ] := rfl

-- G2.4 Whole journal issue (no editor, italic journal lead)
private def recG2_4_issue : CTRRecord :=
  { id := c "g2_4_issue"
    ctrSection := .g02 .g2_4
    date := .published { year := 2024, month := some 10, day := some 5 }
    title := { tokens := [.plainWord (c "Special")] }
    containerTitle := some { text := c "The Tidal Review" }
    volume := some (c "42")
    issue := some (c "3")
    url := some (u "https://example.org/t4")
    accessedDate := some { year := 2025, month := some 1, day := some 2 } }

theorem g2_4_issue_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_4 recG2_4_issue none)) =
      [ (.italic, ch ["The Tidal Review"]),
        (.plain, ch [" (2024), 42(3), Special, 5 October. ",
          "Available at: https://example.org/t4 (Accessed: 2 January 2025)."]) ] := rfl

-- G2.5 Systematic review (database italic, bare article ID, DOI without accessed)
private def recG2_5_review : CTRRecord :=
  { id := c "g2_5_rev"
    ctrSection := .g02 .g2_5
    creators := [mkP "Nadia" "K.", mkP "Horton" "P.", mkP "Sato" "K.", mkP "Reed" "J."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Rapid"), .plainWord (c "screening"), .plainWord (c "methods")] }
    containerTitle := some { text := c "Synthetic Register of Reviews" }
    issue := some (c "2")
    locator := some (.articleNumber (c "SR009812"))
    doi := some (u "https://doi.org/10.5555/example.srr.009812") }

theorem g2_5_review_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format false .g2_5 recG2_5_review none)) =
      [ (.plain, ch ["Nadia, K. "]),
        (.italic, ch ["et al."]),
        (.plain, ch [" (2023) 'Rapid screening methods', "]),
        (.italic, ch ["Synthetic Register of Reviews"]),
        (.plain, ch [", 2, SR009812. Available at: https://doi.org/10.5555/example.srr.009812"]) ] := rfl

-- G2.6 Magazine article (print issue + date range)
private def recG2_6_mag : CTRRecord :=
  { id := c "g2_6_mag"
    ctrSection := .g02 .g2_6
    creators := [mkP "Alverez" "M."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Grid"), .plainWord (c "storage"), .plainWord (c "basics")] }
    containerTitle := some { text := c "Energy Digest" }
    issue := some (c "412")
    eventDate := some (c "10 May")
    locator := some (.single 27) }

theorem g2_6_mag_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_6 recG2_6_mag none)) =
      [ (.plain, ch ["Alverez, M. (2024) 'Grid storage basics', "]),
        (.italic, ch ["Energy Digest"]),
        (.plain, ch [" (412; 10 May), p. 27."]) ] := rfl

-- G2.7 Newspaper article (no author, same-year suffix, and authored with translated title)
private def recG2_7_no_author : CTRRecord :=
  { id := c "g2_7_noauth"
    ctrSection := .g02 .g2_7
    date := .published { year := 2024, month := some 6, day := some 4 }
    title := { tokens := [.plainWord (c "Ferry"), .plainWord (c "schedule"), .plainWord (c "updates")] }
    containerTitle := some { text := c "The Harbour Herald" }
    locator := some (.single 5) }

theorem g2_7_no_author_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_7 recG2_7_no_author (some 'a'))) =
      [ (.italic, ch ["The Harbour Herald"]),
        (.plain, ch [" (2024a) 'Ferry schedule updates', 4 June, p. 5."]) ] := rfl

private def recG2_7_translated : CTRRecord :=
  { id := c "g2_7_trans"
    ctrSection := .g02 .g2_7
    creators := [mkP "Moreau" "C."]
    date := .published { year := 2024, month := some 2, day := some 9 }
    title := { tokens := [.plainWord (c "Ponts"), .plainWord (c "du"), .plainWord (c "nord")] }
    translatedTitle := some (c "'Bridges of the north'")
    containerTitle := some { text := c "Le Courrier" }
    description := some (c "Arts")
    url := some (u "https://example.org/c9")
    accessedDate := some { year := 2025, month := some 2, day := some 5 } }

theorem g2_7_translated_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_7 recG2_7_translated none)) =
      [ (.plain, ch ["Moreau, C. (2024) 'Ponts du nord' ['Bridges of the north']. "]),
        (.italic, ch ["Le Courrier"]),
        (.plain, ch [", 9 February. Arts. Available at: https://example.org/c9 (Accessed: 5 February 2025)."]) ] := rfl

-- G2.8 Comics (whole issue via app + comic strip)
private def recG2_8_issue : CTRRecord :=
  { id := c "g2_8_issue"
    ctrSection := .g02 .g2_8
    date := .published { year := 2024, month := some 5, day := some 1 }
    title := { tokens := [.plainWord (c "Compass"), .plainWord (c "Weekly")] }
    issue := some (c "108")
    collectionName := some (c "Example Comics app")
    accessedDate := some { year := 2024, month := some 5, day := some 3 } }

theorem g2_8_issue_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_8 recG2_8_issue none)) =
      [ (.italic, ch ["Compass weekly"]),
        (.plain, ch [" (2024) 1 May, no. 108. Available at: Example Comics app (Accessed: 3 May 2024)."]) ] := rfl

private def recG2_8_strip : CTRRecord :=
  { id := c "g2_8_strip"
    ctrSection := .g02 .g2_8
    creators := [mkP "Byrne" "L."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Rainy"), .plainWord (c "commute")] }
    containerTitle := some { text := c "Metro Sketch" }
    eventDate := some (c "12 April")
    locator := some (.single 14) }

theorem g2_8_strip_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_8 recG2_8_strip none)) =
      [ (.plain, ch ["Byrne, L. (2024) 'Rainy commute', "]),
        (.italic, ch ["Metro Sketch"]),
        (.plain, ch [", 12 April, p. 14."]) ] := rfl

-- G2.9 Press release
private def recG2_9_press : CTRRecord :=
  { id := c "g2_9_press"
    ctrSection := .g02 .g2_9
    creators := [.organisation { name := c "Northgate Port Authority" }]
    date := .published { year := 2024, month := some 3, day := some 20 }
    title := { tokens := [.plainWord (c "New"), .plainWord (c "berth"), .plainWord (c "opens")] }
    url := some (u "https://example.org/news/new-berth")
    accessedDate := some { year := 2024, month := some 4, day := some 2 } }

theorem g2_9_press_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_9 recG2_9_press none)) =
      [ (.plain, ch ["Northgate Port Authority (2024) ",
          "'New berth opens', 20 March [Press release]. ",
          "Available at: https://example.org/news/new-berth ",
          "(Accessed: 2 April 2024)."]) ] := by
  let cs := ch ["Northgate Port Authority (2024) ",
    "'New berth opens', 20 March [Press release]. ",
    "Available at: https://example.org/news/new-berth ",
    "(Accessed: 2 April 2024)."]
  have h1 : (runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_9 recG2_9_press none))).map
      (fun (s, xs) => (s, xs.take 78)) = [(.plain, cs.take 78)] := rfl
  have h2 : (runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_9 recG2_9_press none))).map
      (fun (s, xs) => (s, xs.drop 78)) = [(.plain, cs.drop 78)] := rfl
  cases h : runsSpec (FormatCommon.renderSegments (Sections.G02.format true .g2_9 recG2_9_press none)) with
  | nil => simp [h] at h1
  | cons p rest =>
    cases rest with
    | cons _ _ => simp [h] at h1
    | nil =>
      rcases p with ⟨st, xs⟩
      simp [h] at h1 h2
      have hst : st = .plain := h1.1
      have hxs : xs = cs := by rw [← List.take_append_drop 78 xs, h1.2, h2.2, List.take_append_drop]
      subst hst; subst hxs; rfl

end CampCite.CTR13.Proofs.G02Examples
