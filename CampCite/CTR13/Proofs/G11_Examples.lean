import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G11_EU_Legal

namespace CampCite.CTR13.Proofs.G11Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def u (s : String)
    (h1 : isCleanChars s.toList = true := by decide)
    (h2 : endsWithDotChars s.toList = false := by decide)
    (h3 : hasHttpSchemeChars s.toList = true := by decide) : NormalizedUrl :=
  NormalizedUrl.mkUrl s h1 h2 h3

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG11_1 : CTRRecord :=
  { id := c "g11_1"
    ctrSection := .g11 .g11_1
    date := .published { year := 2020, month := some 5, day := some 9 }
    title := { tokens := [.properNoun (c "Consolidated"), .properNoun (c "Charter"), .plainWord (c "on"), .properNoun (c "Union"), .properNoun (c "Trade")] }
    containerTitle := some { text := c "Official Journal" }
    series := some (c "C")
    issue := some (c "210")
    locator := some (.numericRange 12 38) }

theorem g11_1_eu_treaty_oj :
    runsSpec (FormatCommon.renderSegments (Sections.G11.format true .g11_1 recG11_1 none)) =
      [ (.italic, ch ["Consolidated Charter on Union Trade"]),
        (.plain, ch [" (2020) "]),
        (.italic, ch ["Official Journal"]),
        (.plain, ch [" C 210, 9 May, pp. 12–38."]) ] := rfl

private def recG11_2_dir : CTRRecord :=
  { id := c "g11_2_dir"
    ctrSection := .g11 .g11_2
    date := .published { year := 2021 }
    title := { tokens := [.properNoun (c "Council"), .plainWord (c "directive"), .properNoun (c "2021/44/EU"), .plainWord (c "on"), .plainWord (c "port"), .plainWord (c "mediation")] }
    containerTitle := some { text := c "Official Journal" }
    issue := some (c "L142")
    locator := some (.single 5) }

theorem g11_2_eu_directive :
    runsSpec (FormatCommon.renderSegments (Sections.G11.format true .g11_2 recG11_2_dir none)) =
      [ (.plain, ch ["'Council directive 2021/44/EU on port mediation' (2021) "]),
        (.italic, ch ["Official Journal"]),
        (.plain, ch [" L142, p. 5."]) ] := rfl

private def recG11_2_dec : CTRRecord :=
  { id := c "g11_2_dec"
    ctrSection := .g11 .g11_2
    date := .published { year := 2022 }
    title := { tokens := [.properNoun (c "Case"), .properNoun (c "M.9012"), .punct (c "–"), .properNoun (c "Alpha/Beta")] }
    identifier := some (c "Commission decision")
    collectionName := some (c "Union-Lex")
    url := some (u "https://example.org/eu/decisions/m9012")
    accessedDate := some { year := 2025, month := some 5, day := some 27 } }

theorem g11_2_commission_decision :
    runsSpec (FormatCommon.renderSegments (Sections.G11.format true .g11_2 recG11_2_dec none)) =
      [ (.plain, ch ["'Case M.9012 – Alpha/Beta' (2022) Commission decision. "]),
        (.italic, ch ["Union-Lex"]),
        (.plain, ch [". Available at: https://example.org/eu/decisions/m9012 (Accessed: 27 May 2025)."]) ] := rfl

private def recG11_3 : CTRRecord :=
  { id := c "g11_3"
    ctrSection := .g11 .g11_3
    date := .published { year := 2019 }
    title := { tokens := [.properNoun (c "Union"), .properNoun (c "Board"), .plainWord (c "v"), .properNoun (c "North"), .properNoun (c "Republic")] }
    identifier := some (c "Case no. C-204/18; ECLI:EU:C:2019:310")
    containerTitle := some { text := c "Union Court Reports" }
    volume := some (c "II")
    locator := some (.statute (c "04120")) }

theorem g11_3_ecj_judgement :
    runsSpec (FormatCommon.renderSegments (Sections.G11.format true .g11_3 recG11_3 none)) =
      [ (.plain, ch ["'Union Board v North Republic' (2019) Case no. C-204/18; ECLI:EU:C:2019:310. "]),
        (.italic, ch ["Union Court Reports"]),
        (.plain, ch [", II, 04120."]) ] := rfl

end CampCite.CTR13.Proofs.G11Examples
