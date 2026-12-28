import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G12_UN_Resolutions

namespace CampCite.CTR13.Proofs.G12Examples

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

private def recG12 : CTRRecord :=
  { id := c "g12"
    ctrSection := .g12
    creators := [.organisation { name := c "World Assembly" }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Clean"), .plainWord (c "oceans"), .plainWord (c "framework")] }
    identifier := some (c "A/RES/78/102")
    url := some (u "https://example.org/res/78-102")
    accessedDate := some { year := 2025, month := some 5, day := some 15 } }

theorem g12_un_resolution :
    runsSpec (FormatCommon.renderSegments (Sections.G12.format true recG12 none)) =
      [ (.plain, ch ["World Assembly (2023) "]),
        (.italic, ch ["Clean oceans framework"]),
        (.plain, ch [". Resolution A/RES/78/102. Available at: https://example.org/res/78-102 (Accessed: 15 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G12Examples
