import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G16_Protocols_Guidelines

namespace CampCite.CTR13.Proofs.G16Examples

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

private def recG16_abbrev : CTRRecord :=
  { id := c "g16_abbrev"
    ctrSection := .g16
    creators := [.organisation { name := c "National Board for Clinical Standards", shortName := some (c "NBCS") }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Winter"), .plainWord (c "respiratory"), .plainWord (c "care")] }
    identifier := some (c "CS204")
    url := some (u "https://example.org/guidance/cs204")
    accessedDate := some { year := 2025, month := some 5, day := some 18 } }

theorem g16_guideline_with_abbrev :
    runsSpec (FormatCommon.renderSegments (Sections.G16.format true recG16_abbrev none)) =
      [ (.plain, ch ["National Board for Clinical Standards [NBCS] (2024) "]),
        (.italic, ch ["Winter respiratory care"]),
        (.plain, ch [". CS204. Available at: https://example.org/guidance/cs204 (Accessed: 18 May 2025)."]) ] := rfl

private def recG16_plain : CTRRecord :=
  { id := c "g16_plain"
    ctrSection := .g16
    creators := [.organisation { name := c "Harbour Clinic Trust" }]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Infusion"), .plainWord (c "safety"), .plainWord (c "protocol")] }
    identifier := some (c "HCT-019")
    url := some (u "https://example.org/protocols/hct-019")
    accessedDate := some { year := 2025, month := some 5, day := some 30 } }

theorem g16_protocol_plain :
    runsSpec (FormatCommon.renderSegments (Sections.G16.format true recG16_plain none)) =
      [ (.plain, ch ["Harbour Clinic Trust (2022) "]),
        (.italic, ch ["Infusion safety protocol"]),
        (.plain, ch [". HCT-019. Available at: https://example.org/protocols/hct-019 (Accessed: 30 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G16Examples
