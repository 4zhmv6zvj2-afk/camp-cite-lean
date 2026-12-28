import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G14_ICJ_Cases

namespace CampCite.CTR13.Proofs.G14Examples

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

private def accMay : PartialDate := { year := 2025, month := some 5, day := some 14 }

private def recG14_basic : CTRRecord :=
  { id := c "g14_basic"
    ctrSection := .g14
    date := .published { year := 2005 }
    title := { tokens := [.properNoun (c "Northern"), .properNoun (c "Shelf"), .punct (c "("), .properNoun (c "Alda"), .plainWord (c "v."), .properNoun (c "Bora"), .punct (c ")")] }
    url := some (u "https://example.org/icj/91")
    accessedDate := some accMay }

theorem g14_icj_case_basic :
    runsSpec (FormatCommon.renderSegments (Sections.G14.format true recG14_basic none)) =
      [ (.plain, ch ["'Northern Shelf (Alda v. Bora)' (2005) "]),
        (.italic, ch ["International Court of Justice cases"]),
        (.plain, ch [". Available at: https://example.org/icj/91 (Accessed: 14 May 2025)."]) ] := rfl

private def recG14_dated : CTRRecord :=
  { id := c "g14_dated"
    ctrSection := .g14
    date := .published { year := 2018 }
    title := { tokens := [.properNoun (c "Estuary"), .properNoun (c "Dispute"), .punct (c "("), .properNoun (c "Cala"), .plainWord (c "v."), .properNoun (c "Dorn"), .punct (c ")")] }
    description := some (c "Judgement of 27 January")
    url := some (u "https://example.org/icj/144")
    accessedDate := some accMay }

theorem g14_icj_case_judgement_date :
    runsSpec (FormatCommon.renderSegments (Sections.G14.format true recG14_dated none)) =
      [ (.plain, ch ["'Estuary Dispute (Cala v. Dorn)' (2018) "]),
        (.italic, ch ["International Court of Justice cases"]),
        (.plain, ch [". Judgement of 27 January. Available at: https://example.org/icj/144 (Accessed: 14 May 2025)."]) ] := rfl

end CampCite.CTR13.Proofs.G14Examples
