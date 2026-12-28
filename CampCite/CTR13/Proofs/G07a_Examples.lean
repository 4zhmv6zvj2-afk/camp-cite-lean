import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G07a_Lectures_VLE

namespace CampCite.CTR13.Proofs.G07aExamples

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

-- G7.1 Live lecture
private def recG7_1 : CTRRecord :=
  { id := c "g7_1_live"
    ctrSection := .g07 .g7_1
    creators := [mkP "Park" "S."]
    date := .published { year := 2024, month := some 2, day := some 21 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "mechanics")] }
    containerTitle := some { text := c "CIV210: Coastal Engineering" }
    publisher := some (c "Northbridge University") }

theorem g7_1_live_lecture_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07a.format true .g7_1 recG7_1 none)) =
      [ (.plain, ch ["Park, S. (2024) 'Wave mechanics' [Lecture]. "]),
        (.italic, ch ["CIV210: Coastal Engineering"]),
        (.plain, ch [". Northbridge University. 21 February."]) ] := rfl

-- G7.2 Recorded lecture (VLE-gated)
private def recG7_2 : CTRRecord :=
  { id := c "g7_2_rec"
    ctrSection := .g07 .g7_2
    creators := [mkP "Osei" "B."]
    date := .published { year := 2024, month := some 3, day := some 21 }
    title := { tokens := [.plainWord (c "Truss"), .plainWord (c "analysis")] }
    containerTitle := some { text := c "ENG104: Structural Design" }
    publisher := some (c "Westford")
    url := some (u "https://example.org/vle/1")
    accessedDate := some { year := 2024, month := some 4, day := some 2 } }

theorem g7_2_recorded_lecture_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07a.format true .g7_2 recG7_2 none)) =
      [ (.plain, ch ["Osei, B. (2024) 'Truss analysis' [Recorded lecture]. "]),
        (.italic, ch ["ENG104: Structural Design"]),
        (.plain, ch [". Westford. 21 March. Available at: https://example.org/vle/1 (Accessed: 2 April 2024)."]) ] := rfl

-- G7.3 Tutor's handout
private def recG7_3 : CTRRecord :=
  { id := c "g7_3_handout"
    ctrSection := .g07 .g7_3
    creators := [mkP "Reed" "J."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Lab"), .plainWord (c "safety"), .plainWord (c "guide")] }
    containerTitle := some { text := c "BIO102: Field Methods" }
    publisher := some (c "Midlands University") }

theorem g7_3_handout_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07a.format true .g7_3 recG7_3 none)) =
      [ (.plain, ch ["Reed, J. (2024) 'Lab safety guide', "]),
        (.italic, ch ["BIO102: Field Methods"]),
        (.plain, ch [". Midlands University. Unpublished."]) ] := rfl

-- G7.4 Tutor's lecture notes in VLE
private def recG7_4 : CTRRecord :=
  { id := c "g7_4_notes"
    ctrSection := .g07 .g7_4
    creators := [mkP "Reed" "J."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Sampling"), .plainWord (c "notes")] }
    containerTitle := some { text := c "BIO102: Field Methods" }
    publisher := some (c "Midlands University")
    url := some (u "https://example.org/vle/bio102")
    accessedDate := some { year := 2024, month := some 4, day := some 7 } }

theorem g7_4_vle_notes_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07a.format true .g7_4 recG7_4 none)) =
      [ (.plain, ch ["Reed, J. (2024) 'Sampling notes', "]),
        (.italic, ch ["BIO102: Field Methods"]),
        (.plain, ch [". Midlands University. Available at: https://example.org/vle/bio102 (Accessed: 7 April 2024)."]) ] := rfl

-- G7.5 Presentation slides
private def recG7_5 : CTRRecord :=
  { id := c "g7_5_slides"
    ctrSection := .g07 .g7_5
    creators := [mkP "Nolan" "T."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Imaging"), .plainWord (c "basics")] }
    containerTitle := some { text := c "RAD201: Clinical Skills" }
    publisher := some (c "Midlands University")
    url := some (u "https://example.org/vle/rad201/slides")
    accessedDate := some { year := 2024, month := some 4, day := some 7 } }

theorem g7_5_slides_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G07a.format true .g7_5 recG7_5 none)) =
      [ (.plain, ch ["Nolan, T. (2024) 'Imaging basics' [Presentation slides]. "]),
        (.italic, ch ["RAD201: Clinical Skills"]),
        (.plain, ch [". Midlands University. Available at: https://example.org/vle/rad201/slides (Accessed: 7 April 2024)."]) ] := rfl

end CampCite.CTR13.Proofs.G07aExamples
