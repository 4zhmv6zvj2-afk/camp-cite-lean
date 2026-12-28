import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G19b_Figures_Photos_Media

namespace CampCite.CTR13.Proofs.G19bExamples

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

private def mkOrg (name : String) (h : isCleanChars name.toList = true := by decide) : Contributor :=
  .organisation { name := c name h }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG19_5_book : CTRRecord :=
  { id := c "g19_5_book"
    ctrSection := .g19 .g19_5
    creators := [mkP "Alden" "P."]
    date := .published { year := 2019 }
    title := { tokens := [.plainWord (c "Timber"), .plainWord (c "bridges"), .plainWord (c "studied")] }
    publisher := some (c "Example Press") }

theorem g19_5_illustration_book_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_5 recG19_5_book none)) =
      [ (.plain, ch ["Alden, P. (2019) "]),
        (.italic, ch ["Timber bridges studied"]),
        (.plain, ch [". Example Press."]) ] := rfl

private def recG19_6a : CTRRecord :=
  { id := c "g19_6a_print"
    ctrSection := .g19 .g19_6a
    creators := [mkP "Lowe" "C."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Dockyard"), .plainWord (c "sunrise")] }
    publisher := some (c "Archive Prints") }

theorem g19_6a_photo_print_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_6a recG19_6a none)) =
      [ (.plain, ch ["Lowe, C. (2024) "]),
        (.italic, ch ["Dockyard sunrise"]),
        (.plain, ch [" [Photograph]. Archive Prints."]) ] := rfl

private def recG19_6b : CTRRecord :=
  { id := c "g19_6b_online"
    ctrSection := .g19 .g19_6b
    creators := [mkOrg "coastal_lens"]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Low"), .plainWord (c "tide"), .plainWord (c "piers")] }
    medium := some (c "ExampleGram")
    url := some (u "https://example.org/photos/low-tide")
    accessedDate := some { year := 2025, month := some 6, day := some 13 } }

theorem g19_6b_photo_online_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_6b recG19_6b none)) =
      [ (.plain, ch ["coastal_lens (2022) "]),
        (.italic, ch ["Low tide piers"]),
        (.plain, ch [" [ExampleGram]. Available at: https://example.org/photos/low-tide (Accessed: 13 June 2025)."]) ] := rfl

private def recG19_6c : CTRRecord :=
  { id := c "g19_6c_nocreator"
    ctrSection := .g19 .g19_6c
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Autumn"), .plainWord (c "parade")] }
    medium := some (c "Photo")
    url := some (u "https://example.org/p1")
    accessedDate := some { year := 2025, month := some 6, day := some 1 } }

theorem g19_6c_no_creator_image_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_6c recG19_6c none)) =
      [ (.italic, ch ["Autumn parade"]),
        (.plain, ch [" (2024) [Photo]. Available at: https://example.org/p1 (Accessed: 1 June 2025)."]) ] := rfl

private def recG19_7 : CTRRecord :=
  { id := c "g19_7_gif"
    ctrSection := .g19 .g19_7
    creators := [mkP "Doran" "F."]
    date := .published { year := 2024, month := some 6, day := some 6 }
    title := { tokens := [.plainWord (c "Direct"), .plainWord (c "message")] }
    recipient := some (c "Alex Mercer") }

theorem g19_7_gif_personal_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_7 recG19_7 none)) =
      [ (.plain, ch ["Doran, F. (2024) Direct message to Alex Mercer, 6 June."]) ] := rfl

private def recG19_8 : CTRRecord :=
  { id := c "g19_8_info"
    ctrSection := .g19 .g19_8
    creators := [mkOrg "Example Health Board"]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Core"), .plainWord (c "care"), .plainWord (c "priorities")] }
    medium := some (c "Wordcloud")
    url := some (u "https://example.org/infographics/care")
    accessedDate := some { year := 2025, month := some 5, day := some 21 } }

theorem g19_8_infographic_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_8 recG19_8 none)) =
      [ (.plain, ch ["Example Health Board (2023) "]),
        (.italic, ch ["Core care priorities"]),
        (.plain, ch [" [Wordcloud]. Available at: https://example.org/infographics/care (Accessed: 21 May 2025)."]) ] := rfl

private def recG19_9 : CTRRecord :=
  { id := c "g19_9_clip"
    ctrSection := .g19 .g19_9
    date := .noDate
    title := { tokens := [.plainWord (c "Library"), .plainWord (c "icon"), .plainWord (c "#1042")] }
    url := some (u "https://example.org/clipart/1042")
    accessedDate := some { year := 2025, month := some 6, day := some 15 } }

theorem g19_9_clip_art_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_9 recG19_9 none)) =
      [ (.italic, ch ["Library icon #1042"]),
        (.plain, ch [" (no date) [Clip art]. Available at: https://example.org/clipart/1042 (Accessed: 15 June 2025)."]) ] := rfl

private def recG19_10 : CTRRecord :=
  { id := c "g19_10_stock"
    ctrSection := .g19 .g19_10
    date := .noDate
    title := { tokens := [.plainWord (c "Blue"), .plainWord (c "harbour"), .plainWord (c "boats")] }
    medium := some (c "Example stock image")
    accessedDate := some { year := 2025, month := some 5, day := some 16 } }

theorem g19_10_stock_image_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_10 recG19_10 none)) =
      [ (.italic, ch ["Blue harbour boats"]),
        (.plain, ch [" (no date) [Example stock image]. (Accessed: 16 May 2025)."]) ] := rfl

private def recG19_11 : CTRRecord :=
  { id := c "g19_11_adapted"
    ctrSection := .g19 .g19_11
    creators := [mkP "Kerr" "G."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Cell"), .plainWord (c "membrane"), .plainWord (c "diagram")] }
    url := some (u "https://example.org/images/cell-membrane")
    accessedDate := some { year := 2025, month := some 5, day := some 15 } }

theorem g19_11_adapted_image_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_11 recG19_11 none)) =
      [ (.plain, ch ["Kerr, G. (2024) "]),
        (.italic, ch ["Cell membrane diagram"]),
        (.plain, ch [" [Image]. Available at: https://example.org/images/cell-membrane (Accessed: 15 May 2025)."]) ] := rfl

private def recG19_12_db : CTRRecord :=
  { id := c "g19_12_db"
    ctrSection := .g19 .g19_12
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "The"), .plainWord (c "rib"), .plainWord (c "cage")] }
    medium := some (c "X-ray")
    url := some (u "https://example.org/m1")
    accessedDate := some { year := 2025, month := some 6, day := some 2 } }

theorem g19_12_medical_db_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_12 recG19_12_db none)) =
      [ (.italic, ch ["The rib cage"]),
        (.plain, ch [" (2022) [X-ray]. Available at: https://example.org/m1 (Accessed: 2 June 2025)."]) ] := rfl

private def recG19_12_clinical : CTRRecord :=
  { id := c "g19_12_clin"
    ctrSection := .g19 .g19_12
    creators := [mkOrg "Patient A"]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Right"), .plainWord (c "wrist"), .plainWord (c "joint")] }
    medium := some (c "X-ray")
    venue := some (c "Norwich")
    publisher := some (c "Example General Infirmary") }

theorem g19_12_medical_clinical_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_12 recG19_12_clinical none)) =
      [ (.plain, ch ["[Patient A] (2024) "]),
        (.italic, ch ["Right wrist joint"]),
        (.plain, ch [" [X-ray]. Norwich: Example General Infirmary."]) ] := rfl

private def recG19_20 : CTRRecord :=
  { id := c "g19_20_cart"
    ctrSection := .g19 .g19_20
    creators := [mkP "Finch" "H."]
    date := .published { year := 2024, month := some 5, day := some 4 }
    title := { tokens := [.plainWord (c "Queue"), .plainWord (c "at"), .plainWord (c "the"),
      .plainWord (c "pier")] }
    containerTitle := some { text := c "The Weekend Dispatch" }
    url := some (u "https://example.org/cartoons/pier-queue")
    accessedDate := some { year := 2025, month := some 7, day := some 2 } }

theorem g19_20_cartoon_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_20 recG19_20 none)) =
      [ (.plain, ch ["Finch, H. (2024) 'Queue at the pier' [Cartoon]. "]),
        (.italic, ch ["The Weekend Dispatch"]),
        (.plain, ch [", 4 May. Available at: https://example.org/cartoons/pier-queue (Accessed: 2 July 2025)."]) ] := rfl

private def recG19_21_copy : CTRRecord :=
  { id := c "g19_21_copy"
    ctrSection := .g19 .g19_21
    creators := [mkP "Rojas" "M."]
    date := .noDate
    title := { tokens := [.plainWord (c "Blue"), .plainWord (c "violin")] }
    description := some (c "84cm x 48cm") }

theorem g19_21_poster_copy_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_21 recG19_21_copy none)) =
      [ (.plain, ch ["Rojas, M. (no date) "]),
        (.italic, ch ["Blue violin"]),
        (.plain, ch [" [Poster]. 84cm x 48cm."]) ] := rfl

private def recG19_21_exh : CTRRecord :=
  { id := c "g19_21_exh"
    ctrSection := .g19 .g19_21
    creators := [mkP "Ward" "K."]
    date := .published { year := 2003 }
    title := { tokens := [.plainWord (c "Prints"), .plainWord (c "and"), .plainWord (c "folios")] }
    venue := some (c "Exhibited at City Art Centre, Bath")
    eventDate := some (c "5 December 2003 to 8 March 2004") }

theorem g19_21_poster_exhibition_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G19b.format true .g19_21 recG19_21_exh none)) =
      [ (.plain, ch ["Ward, K. (2003) "]),
        (.italic, ch ["Prints and folios"]),
        (.plain, ch [" [Poster]. Exhibited at City Art Centre, Bath. 5 December 2003 to 8 March 2004."]) ] := rfl

theorem g19b_unsupported_returns_empty :
    (Sections.G19b.format true .g19_13a recG19_21_copy none,
     Sections.G19b.format true .g19_19 recG19_21_copy none,
     Sections.G19b.format true .g19_25 recG19_21_copy none,
     Sections.G19b.diagnose .g19_14 recG19_21_copy) = ([], [], [], []) := rfl

end CampCite.CTR13.Proofs.G19bExamples
