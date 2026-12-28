import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G13_Treaties

namespace CampCite.CTR13.Proofs.G13Examples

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

private def recG13 : CTRRecord :=
  { id := c "g13"
    ctrSection := .g13
    date := .published { year := 1978 }
    title := { tokens := [.plainWord (c "Convention"), .plainWord (c "on"), .plainWord (c "coastal"), .plainWord (c "wetlands")] }
    identifier := some (c "3104")
    containerTitle := some { text := c "International Treaty Series" }
    volume := some (c "214")
    locator := some (.numericRange 88 119)
    url := some (u "https://example.org/treaties/3104")
    accessedDate := some { year := 2025, month := some 5, day := some 17 } }

theorem g13_international_treaty :
    runsSpec (FormatCommon.renderSegments (Sections.G13.format true recG13 none)) =
      [ (.italic, ch ["Convention on coastal wetlands"]),
        (.plain, ch [" (1978) Treaty no. 3104. "]),
        (.italic, ch ["International Treaty Series"]),
        (.plain, ch [", 214, pp. 88–119. Available at: https://example.org/treaties/3104 (Accessed: 17 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G13Examples
