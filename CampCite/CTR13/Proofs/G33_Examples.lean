import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G33_AI

namespace CampCite.CTR13.Proofs.G33Examples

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

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG33_1 : CTRRecord :=
  { id := c "g33_1_priv"
    ctrSection := .g33 .g33_1
    creators := [.organisation { name := c "ExampleAI" }]
    date := .published { year := 2024, month := some 4, day := some 2 }
    medium := some (c "AssistantBot response")
    recipient := some (c "Alex Mercer") }

theorem g33_1_private_ai_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_1 recG33_1 none)) =
      [ (.plain, ch ["ExampleAI (2024) AssistantBot response to Alex Mercer, 2 April."]) ] := rfl

private def recG33_2 : CTRRecord :=
  { id := c "g33_2_third"
    ctrSection := .g33 .g33_2
    creators := [.organisation { name := c "SampleArt AI" }]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Abstract"), .plainWord (c "harbour"), .plainWord (c "sunrise")]
    url := some (u "https://example.org/ai/sunrise")
    accessedDate := some { year := 2025, month := some 5, day := some 1 } }

theorem g33_2_third_party_ai_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_2 recG33_2 none)) =
      [ (.plain, ch ["SampleArt AI (2024) "]),
        (.italic, ch ["Abstract harbour sunrise"]),
        (.plain, ch [" [Digital art]. Available at: https://example.org/ai/sunrise (Accessed: 1 May 2025)."]) ] := rfl

private def recG33_3a : CTRRecord :=
  { id := c "g33_3a_text"
    ctrSection := .g33 .g33_3a
    creators := [.organisation { name := c "ExampleAI" }]
    date := .published { year := 2024, month := some 5, day := some 23 }
    description := some (c "ModelOne")
    title := wt [.plainWord (c "List"), .plainWord (c "three"), .plainWord (c "tidal"), .plainWord (c "hazards")]
    url := some (u "https://example.org/ai/share/text1")
    accessedDate := some { year := 2025, month := some 5, day := some 31 } }

theorem g33_3a_ai_text_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_3a recG33_3a none)) =
      [ (.plain, ch ["ExampleAI (2024) AI-generated text by ModelOne ",
                     "with prompt 'List three tidal hazards', 23 May. ",
                     "Available at: https://example.org/ai/share/text1 ",
                     "(Accessed: 31 May 2025)."]) ] := by decide

private def recG33_3b : CTRRecord :=
  { id := c "g33_3b_code"
    ctrSection := .g33 .g33_3b
    creators := [.organisation { name := c "ExampleAI" }]
    date := .published { year := 2024, month := some 5, day := some 28 }
    description := some (c "CodeModel")
    title := wt [.plainWord (c "Write"), .plainWord (c "a"), .plainWord (c "sorting"), .plainWord (c "helper")]
    url := some (u "https://example.org/ai/share/code1")
    accessedDate := some { year := 2025, month := some 5, day := some 31 } }

theorem g33_3b_ai_code_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_3b recG33_3b none)) =
      [ (.plain, ch ["ExampleAI (2024) AI-generated code by CodeModel ",
                     "with prompt 'Write a sorting helper', 28 May. ",
                     "Available at: https://example.org/ai/share/code1 ",
                     "(Accessed: 31 May 2025)."]) ] := by decide

private def recG33_3c : CTRRecord :=
  { id := c "g33_3c_music"
    ctrSection := .g33 .g33_3c
    creators := [.organisation { name := c "AudioGen" }]
    date := .published { year := 2024, month := some 5, day := some 28 }
    description := some (c "MelodyModel")
    title := wt [.plainWord (c "Compose"), .plainWord (c "a"), .plainWord (c "short"), .plainWord (c "cello"), .plainWord (c "prelude")]
    url := some (u "https://example.org/ai/share/music1")
    accessedDate := some { year := 2025, month := some 5, day := some 31 } }

theorem g33_3c_ai_music_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_3c recG33_3c none)) =
      [ (.plain, ch ["AudioGen (2024) AI-generated music by MelodyModel ",
                     "with prompt 'Compose a short cello prelude', 28 May. ",
                     "Available at: https://example.org/ai/share/music1 ",
                     "(Accessed: 31 May 2025)."]) ] := by decide

private def recG33_3d : CTRRecord :=
  { id := c "g33_3d_video"
    ctrSection := .g33 .g33_3d
    creators := [.organisation { name := c "MotionGen" }]
    date := .published { year := 2024, month := some 5, day := some 28 }
    description := some (c "ClipModel")
    title := wt [.plainWord (c "Create"), .plainWord (c "a"), .plainWord (c "harbour"), .plainWord (c "timelapse")]
    url := some (u "https://example.org/ai/share/video1")
    accessedDate := some { year := 2025, month := some 5, day := some 31 } }

theorem g33_3d_ai_video_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_3d recG33_3d none)) =
      [ (.plain, ch ["MotionGen (2024) AI-generated video by ClipModel ",
                     "with prompt 'Create a harbour timelapse', 28 May. ",
                     "Available at: https://example.org/ai/share/video1 ",
                     "(Accessed: 31 May 2025)."]) ] := by decide

private def recG33_3e : CTRRecord :=
  { id := c "g33_3e_image"
    ctrSection := .g33 .g33_3e
    creators := [.organisation { name := c "PixelGen" }]
    date := .published { year := 2024, month := some 5, day := some 23 }
    description := some (c "ImageModel")
    title := wt [.plainWord (c "Draw"), .plainWord (c "a"), .plainWord (c "stone"), .plainWord (c "lighthouse")]
    url := some (u "https://example.org/ai/share/img1")
    accessedDate := some { year := 2025, month := some 5, day := some 31 } }

theorem g33_3e_ai_image_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G33.format true .g33_3e recG33_3e none)) =
      [ (.plain, ch ["PixelGen (2024) AI-generated image by ImageModel ",
                     "with prompt 'Draw a stone lighthouse', 23 May. ",
                     "Available at: https://example.org/ai/share/img1 ",
                     "(Accessed: 31 May 2025)."]) ] := by decide

end CampCite.CTR13.Proofs.G33Examples
