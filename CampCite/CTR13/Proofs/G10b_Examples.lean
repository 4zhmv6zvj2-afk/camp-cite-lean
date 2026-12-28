import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G10b_Cases_Reports

namespace CampCite.CTR13.Proofs.G10bExamples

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

private def recG10_10_jur : CTRRecord :=
  { id := c "g10_10_jur"
    ctrSection := .g10 .g10_10
    date := .published { year := 2021 }
    title := { tokens := [.properNoun (c "Coastal"), .properNoun (c "Safety"), .properNoun (c "Act"), .properNoun (c "2021")] }
    identifier := some (c "no. 19")
    jurisdiction := some (c "Estonia")
    url := some (u "https://example.org/statutes/csa-2021")
    accessedDate := some accMay }

theorem g10_10_cross_jurisdiction_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_10 recG10_10_jur none)) =
      [ (.italic, ch ["Coastal Safety Act 2021, no. 19"]),
        (.plain, ch [" (Estonia). Available at: https://example.org/statutes/csa-2021 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_10_dev : CTRRecord :=
  { id := c "g10_10_dev"
    ctrSection := .g10 .g10_10
    date := .published { year := 2020 }
    title := { tokens := [.properNoun (c "Parks"), .punct (c "("), .properNoun (c "Northland"), .punct (c ")"), .properNoun (c "Act"), .properNoun (c "2020")] }
    identifier := some (c "asp 4")
    url := some (u "https://example.org/statutes/parks-2020")
    accessedDate := some accMay }

theorem g10_10_devolved_act :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_10 recG10_10_dev none)) =
      [ (.italic, ch ["Parks (Northland) Act 2020"]),
        (.plain, ch [" (asp 4). Available at: https://example.org/statutes/parks-2020 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_11 : CTRRecord :=
  { id := c "g10_11"
    ctrSection := .g10 .g10_11
    creators := [mkOrg "Civil Law Panel"]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Appeals"), .plainWord (c "after"), .plainWord (c "new"), .plainWord (c "evidence")] }
    identifier := some (c "CLP No 112, Cm 408")
    publisher := some (c "Official Press") }

theorem g10_11_law_commission_report :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_11 recG10_11 none)) =
      [ (.plain, ch ["Civil Law Panel (2022) "]),
        (.italic, ch ["Appeals after new evidence"]),
        (.plain, ch [". (CLP No 112, Cm 408). Official Press."]) ] := rfl

private def recG10_12 : CTRRecord :=
  { id := c "g10_12"
    ctrSection := .g10 .g10_12
    creators := [mkOrg "Ministry of Trade"]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Fair"), .plainWord (c "wages"), .plainWord (c "policy"), .plainWord (c "review")] }
    identifier := some (c "Cm 8810")
    url := some (u "https://example.org/cmd/8810")
    accessedDate := some accMay }

theorem g10_12_command_paper :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_12 recG10_12 none)) =
      [ (.plain, ch ["Ministry of Trade (2023) "]),
        (.italic, ch ["Fair wages policy review"]),
        (.plain, ch [" (Cm 8810). Available at: https://example.org/cmd/8810 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_13a : CTRRecord :=
  { id := c "g10_13a"
    ctrSection := .g10 .g10_13a
    date := .published { year := 1995 }
    title := { tokens := [.properNoun (c "R"), .plainWord (c "v."), .properNoun (c "Mercer"), .punct (c "("), .properNoun (c "Ada"), .punct (c ")")] }
    containerTitle := some { text := c "Weekly Court Reports" }
    volume := some (c "2")
    locator := some (.numericRange 114 121) }

theorem g10_13a_legacy_law_report :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_13a recG10_13a none)) =
      [ (.plain, ch ["'R v. Mercer (Ada)' (1995) "]),
        (.italic, ch ["Weekly Court Reports"]),
        (.plain, ch [", 2, pp. 114–121."]) ] := rfl

private def recG10_13b : CTRRecord :=
  { id := c "g10_13b"
    ctrSection := .g10 .g10_13b
    date := .published { year := 2021 }
    title := { tokens := [.properNoun (c "Ortega"), .plainWord (c "v."), .properNoun (c "Customs"), .properNoun (c "Board")] }
    identifier := some (c "Supreme Court, case 27")
    collectionName := some (c "Legal Archive")
    url := some (u "https://example.org/cases/2021/27")
    accessedDate := some accMay }

theorem g10_13b_neutral_citation_case :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_13b recG10_13b none)) =
      [ (.plain, ch ["'Ortega v. Customs Board' (2021) Supreme Court, case 27. "]),
        (.italic, ch ["Legal Archive"]),
        (.plain, ch [". Available at: https://example.org/cases/2021/27 (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_13c : CTRRecord :=
  { id := c "g10_13c"
    ctrSection := .g10 .g10_13c
    creators := [mkOrg "Northgate Chambers"]
    date := .published { year := 2022 }
    title := { tokens := [.acronym (c "AB"), .plainWord (c "v"), .properNoun (c "City"), .properNoun (c "Council")] }
    collectionName := some (c "CaseHub")
    url := some (u "https://example.org/analyses/ab-v-city")
    accessedDate := some accMay }

theorem g10_13c_case_analysis :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_13c recG10_13c none)) =
      [ (.plain, ch ["Northgate Chambers (2022) 'AB v City Council'. "]),
        (.italic, ch ["CaseHub"]),
        (.plain, ch [". Available at: https://example.org/analyses/ab-v-city (Accessed: 17 May 2025)."]) ] := rfl

private def recG10_14_auth : CTRRecord :=
  { id := c "g10_14_auth"
    ctrSection := .g10 .g10_14
    creators := [mkP "Vidal" "H."]
    date := .published { year := 2020 }
    title := { tokens := [.plainWord (c "Report"), .plainWord (c "of"), .plainWord (c "the"), .plainWord (c "bridge"), .plainWord (c "safety"), .plainWord (c "inquiry")] }
    identifier := some (c "LC 411")
    publisher := some (c "Official Press") }

theorem g10_14_public_inquiry_author :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_14 recG10_14_auth none)) =
      [ (.plain, ch ["Vidal, H. (2020) "]),
        (.italic, ch ["Report of the bridge safety inquiry"]),
        (.plain, ch [" (LC 411). Official Press."]) ] := rfl

private def recG10_14_noauth : CTRRecord :=
  { id := c "g10_14_noauth"
    ctrSection := .g10 .g10_14
    date := .published { year := 2019 }
    title := { tokens := [.properNoun (c "Baytown."), .properNoun (c "Report"), .plainWord (c "of"), .plainWord (c "the"), .plainWord (c "independent"), .plainWord (c "panel")] }
    identifier := some (c "LC 219")
    url := some (u "https://example.org/inquiries/baytown")
    accessedDate := some accMay }

theorem g10_14_public_inquiry_no_author :
    runsSpec (FormatCommon.renderSegments (Sections.G10b.format true .g10_14 recG10_14_noauth none)) =
      [ (.italic, ch ["Baytown. Report of the independent panel"]),
        (.plain, ch [" (2019) (LC 219). Available at: https://example.org/inquiries/baytown (Accessed: 17 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G10bExamples
