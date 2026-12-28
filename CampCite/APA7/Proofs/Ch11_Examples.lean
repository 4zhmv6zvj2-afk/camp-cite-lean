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

theorem apa_10_11_test_refused :
    (planDocument { records := [{ id := c "u1", apaSection := .ch10_11_test_scale }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_6_constitutions_refused :
    (planDocument { records := [{ id := c "u2", apaSection := .ch11_6_constitutions }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_7_admin_reg_refused :
    (planDocument { records := [{ id := c "u3", apaSection := .ch11_7_admin_reg }], clusters := [] }).verdict = .refused := rfl

theorem apa_11_8_leg_history_refused :
    (planDocument { records := [{ id := c "u4", apaSection := .ch11_8_leg_history }], clusters := [] }).verdict = .refused := rfl

end CampCite.APA7.Proofs
