import CampCite.APA7.Plan

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def pw (s : String) (h : isCleanChars s.toList = true := by decide) : TitleToken :=
  .plainWord (CleanText.mkClean s h)

private def recCaseUs : APARecord :=
  { id := c "c_us", apaSection := .ch11_4_case
    title := { tokens := [pw "Harbour", pw "Co.", pw "v.", pw "Northbridge", pw "Board"] }
    legalCitation := some (c "347 U.S. 483")
    court := some (c "U.S. Supreme Court")
    date := .published { year := 1954 } }

theorem apa_11_4_case_us_example :
    (renderReference recCaseUs none).plainChars =
    ch ["Harbour Co. v. Northbridge Board, 347 U.S. 483 (1954)."] := by decide

theorem apa_11_4_case_in_text_italic :
    ((planDocument { records := [recCaseUs]
                     clusters := [{ id := c "cl", mode := .parenthetical,
                                    items := [{ recordId := c "c_us" }] }] }).renderedClusters.head?.map
      (fun rc => rc.content)) =
    some [ StyledText.plainRun (c "("),
           StyledText.italicRun (c "Harbour Co. v. Northbridge Board"),
           StyledText.plainRun (c ", 1954)") ] := by decide

private def recCaseUk : APARecord :=
  { id := c "c_uk", apaSection := .ch11_4_case
    title := { tokens := [pw "R", pw "(North)", pw "v", pw "Harbour", pw "Minister"] }
    legalCitation := some (c "[2019] UKSC 41")
    court := some (c "UK Supreme Court")
    date := .published { year := 2019 }
    url := some (NormalizedUrl.mkUrl "https://example.org/uksc/2019/41") }

theorem apa_11_4_case_uk_example :
    (renderReference recCaseUk none).plainChars =
    ch ["R (North) v Harbour Minister, [2019] UKSC 41. https://example.org/uksc/2019/41"] := by decide

private def recCaseCn : APARecord :=
  { id := c "c_cn", apaSection := .ch11_4_case
    title := { tokens := [pw "Zhang", pw "v.", pw "Li"] }
    translatedTitle := some (c "张某诉李某")
    legalCitation := some (c "（2021）最高法民终123号")
    court := some (c "Supreme People's Court")
    date := .published { year := 2021 } }

theorem apa_11_4_case_cn_example :
    (renderReference recCaseCn none).plainChars =
    ch ["Zhang v. Li [张某诉李某], （2021）最高法民终123号 (Supreme People's Court)."] := by decide

private def recLegUs : APARecord :=
  { id := c "l_us", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Coastal", pw "Access", pw "Act", pw "of", pw "1990"] }
    legalCitation := some (c "42 U.S.C. § 12101 et seq.")
    date := .published { year := 1990 } }

theorem apa_11_5_legislation_us_example :
    (renderReference recLegUs none).plainChars =
    ch ["Coastal Access Act of 1990, 42 U.S.C. § 12101 et seq. (1990)."] := by decide

private def recLegUk : APARecord :=
  { id := c "l_uk", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Harbour", pw "Safety", pw "Act", pw "2010"] }
    legalCitation := some (c "c. 15")
    jurisdiction := some (c "UK")
    date := .published { year := 2010 }
    url := some (NormalizedUrl.mkUrl "https://example.org/ukpga/2010/15") }

theorem apa_11_5_legislation_uk_example :
    (renderReference recLegUk none).plainChars =
    ch ["Harbour Safety Act 2010, c. 15. https://example.org/ukpga/2010/15"] := by decide

theorem apa_11_5_legislation_uk_in_text_roman_dedup_year :
    ((planDocument { records := [recLegUk]
                     clusters := [{ id := c "cl", mode := .parenthetical,
                                    items := [{ recordId := c "l_uk",
                                                locator := some (.statute (c "s. 13")) }] }] }).renderedClusters.head?.map
      (fun rc => rc.content)) =
    some [StyledText.plainRun (c "(Harbour Safety Act 2010, s. 13)")] := by decide

private def recLegHk : APARecord :=
  { id := c "l_hk", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Harbour", pw "Data", pw "(Privacy)", pw "Ordinance"] }
    legalCitation := some (c "Cap. 486")
    jurisdiction := some (c "HK")
    date := .noDate
    url := some (NormalizedUrl.mkUrl "https://example.org/hk/cap486") }

theorem apa_11_5_legislation_hk_example :
    (renderReference recLegHk none).plainChars =
    ch ["Harbour Data (Privacy) Ordinance, Cap. 486. https://example.org/hk/cap486"] := by decide

theorem apa_11_5_legislation_hk_in_text_omits_nd :
    ((planDocument { records := [recLegHk]
                     clusters := [{ id := c "cl", mode := .parenthetical,
                                    items := [{ recordId := c "l_hk" }] }] }).renderedClusters.head?.map
      (fun rc => rc.content)) =
    some [StyledText.plainRun (c "(Harbour Data (Privacy) Ordinance)")] := by decide

private def recLegAu : APARecord :=
  { id := c "l_au", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Coastal", pw "Privacy", pw "Act", pw "1988"] }
    legalCitation := some (c "(Cth)")
    jurisdiction := some (c "AU")
    date := .published { year := 1988 } }

theorem apa_11_5_legislation_au_example :
    (renderReference recLegAu none).plainChars =
    ch ["Coastal Privacy Act 1988 (Cth)."] := by decide

private def recLegEu : APARecord :=
  { id := c "l_eu", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Regulation", pw "(EU)", pw "2016/679"] }
    jurisdiction := some (c "EU")
    date := .published { year := 2016 } }

theorem apa_11_5_legislation_eu_example :
    (renderReference recLegEu none).plainChars =
    ch ["Regulation (EU) 2016/679."] := by decide

private def recLegSectionUndated : APARecord :=
  { id := c "l_sec", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Harbour", pw "Charter", pw "of", pw "1875"] }
    legalCitation := some (c "42 U.S.C. § 1998e")
    date := .noDate }

theorem apa_11_5_legislation_title_year_before_section_num :
    ((planDocument { records := [recLegSectionUndated]
                     clusters := [{ id := c "cl", mode := .parenthetical,
                                    items := [{ recordId := c "l_sec" }] }] }).renderedClusters.head?.map
      (fun rc => rc.content)) =
    some [StyledText.plainRun (c "(Harbour Charter of 1875)")] := by decide

private def recCaseReporterUndated : APARecord :=
  { id := c "c_rep_nd", apaSection := .ch11_4_case
    title := { tokens := [pw "North", pw "v.", pw "South"] }
    legalCitation := some (c "210 F.3d 1997")
    court := some (c "4th Cir.")
    date := .noDate }

theorem apa_11_4_case_reporter_page_not_year :
    (renderReference recCaseReporterUndated none).plainChars =
    ch ["North v. South, 210 F.3d 1997 (4th Cir.)."] := by decide

private def recLegSiYear : APARecord :=
  { id := c "l_si", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Port", pw "Order"] }
    legalCitation := some (c "SI No. 1986 of 2021")
    jurisdiction := some (c "UK")
    date := .noDate }

theorem apa_11_5_legislation_prefers_of_year :
    ((planDocument { records := [recLegSiYear]
                     clusters := [{ id := c "cl", mode := .parenthetical,
                                    items := [{ recordId := c "l_si" }] }] }).renderedClusters.head?.map
      (fun rc => rc.content)) =
    some [StyledText.plainRun (c "(Port Order, 2021)")] := by decide

private def recCaseAbbrevUnreported : APARecord :=
  { id := c "c_unrep", apaSection := .ch11_4_case
    title := { tokens := [pw "North", pw "v.", pw "Harbour", pw "Corp."] }
    legalCitation := some (c "No. 24-cv-10")
    court := some (c "S.D.N.Y.")
    date := .published { year := 2024, month := some 4, day := some 9 } }

theorem apa_11_4_case_abbrev_and_unreported_full_date :
    (renderReference recCaseAbbrevUnreported none).plainChars =
    ch ["North v. Harbour Corp., No. 24-cv-10 (S.D.N.Y. April 9, 2024)."] := by decide

private def recCaseAbbrevTerminal : APARecord :=
  { id := c "c_term", apaSection := .ch11_4_case
    title := { tokens := [pw "North", pw "v.", pw "Harbour", pw "Ltd."] }
    date := .noDate }

theorem apa_11_4_case_abbrev_no_double_period :
    (renderReference recCaseAbbrevTerminal none).plainChars =
    ch ["North v. Harbour Ltd. (n.d.)."] := by decide

private def recLegUkSecBoundary : APARecord :=
  { id := c "l_sec_b", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Dock", pw "Act"] }
    legalCitation := some (c "Sec. 4")
    jurisdiction := some (c "UK")
    date := .published { year := 2022 } }

theorem apa_11_5_uk_sec_boundary_keeps_jurisdiction :
    (renderReference recLegUkSecBoundary none).plainChars =
    ch ["Dock Act, Sec. 4 (UK 2022)."] := by decide

private def recLegSpelledUk : APARecord :=
  { id := c "l_sp_uk", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Dock", pw "Act", pw "2022"] }
    legalCitation := some (c "c. 8")
    jurisdiction := some (c "United Kingdom")
    date := .published { year := 2022 } }

theorem apa_11_5_spelled_jurisdiction_deduped :
    (renderReference recLegSpelledUk none).plainChars =
    ch ["Dock Act 2022, c. 8."] := by decide

private def recLegWithLocator : APARecord :=
  { id := c "l_loc", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Coastal", pw "Statute"] }
    legalCitation := some (c "42 U.S.C.")
    locator := some (.statute (c "§ 4010"))
    date := .published { year := 2019 } }

theorem apa_11_5_legislation_renders_locator :
    (renderReference recLegWithLocator none).plainChars =
    ch ["Coastal Statute, 42 U.S.C. § 4010 (2019)."] := by decide

private def recCaseEuF : APARecord :=
  { id := c "c_euf", apaSection := .ch11_4_case
    title := { tokens := [pw "Port", pw "v.", pw "Agency"] }
    legalCitation := some (c "ECLI:EU:F:2016:50")
    court := some (c "EU Civil Service Tribunal")
    date := .published { year := 2016 } }

private def recCaseCaScc : APARecord :=
  { id := c "c_scc", apaSection := .ch11_4_case
    title := { tokens := [pw "R", pw "v", pw "Harbour"] }
    legalCitation := some (c "2021 SCC 9")
    court := some (c "Supreme Court of Canada")
    date := .published { year := 2021 } }

private def recCaseSaLeadingYr : APARecord :=
  { id := c "c_sa", apaSection := .ch11_4_case
    title := { tokens := [pw "Harbour", pw "v", pw "State"] }
    legalCitation := some (c "2021 (2) SA 4")
    date := .published { year := 2021 } }

theorem apa_11_4_ecli_f_scc_and_leading_year :
    (renderReference recCaseEuF none).plainChars =
      ch ["Port v. Agency, ECLI:EU:F:2016:50."] ∧
    (renderReference recCaseCaScc none).plainChars =
      ch ["R v Harbour, 2021 SCC 9."] ∧
    (renderReference recCaseSaLeadingYr none).plainChars =
      ch ["Harbour v State, 2021 (2) SA 4."] := by decide

private def recCaseCourtBoundary : APARecord :=
  { id := c "c_cb", apaSection := .ch11_4_case
    title := { tokens := [pw "Harbour", pw "v.", pw "Pier"] }
    legalCitation := some (c "50 IFCA 12")
    court := some (c "Regional Court")
    date := .published { year := 2022 } }

theorem apa_11_4_court_token_word_boundary :
    (renderReference recCaseCourtBoundary none).plainChars =
    ch ["Harbour v. Pier, 50 IFCA 12 (Regional Court 2022)."] := by decide

theorem apa_10_11_test_refused :
    (planDocument { records := [{ id := c "u1", apaSection := .ch10_11_test_scale }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_6_constitutions_refused :
    (planDocument { records := [{ id := c "u2", apaSection := .ch11_6_constitutions }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_7_admin_reg_refused :
    (planDocument { records := [{ id := c "u3", apaSection := .ch11_7_admin_reg }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_8_leg_history_refused :
    (planDocument { records := [{ id := c "u4", apaSection := .ch11_8_leg_history }], clusters := [] }).verdict = .refused := rfl

private def recLegUsCfr : APARecord :=
  { id := c "l_cfr", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Harbour", pw "Safety", pw "Rule"] }
    titlePreserveCase := true
    legalCitation := some (c "46 C.F.R. § 10.1")
    jurisdiction := some (c "US")
    date := .published { year := 2022 } }

private def recLegUsStateCode : APARecord :=
  { id := c "l_ccr", apaSection := .ch11_5_legislation
    title := { tokens := [pw "Coastal", pw "Standards", pw "Rule"] }
    titlePreserveCase := true
    legalCitation := some (c "16 CCR § 204")
    jurisdiction := some (c "US")
    date := .published { year := 2023 } }

theorem apa_11_5_legislation_us_reg_codes_no_dup_us :
    (renderReference recLegUsCfr none).plainChars =
      ch ["Harbour Safety Rule, 46 C.F.R. § 10.1 (2022)."] ∧
    (renderReference recLegUsStateCode none).plainChars =
      ch ["Coastal Standards Rule, 16 CCR § 204 (2023)."] := by decide

end CampCite.APA7.Proofs
