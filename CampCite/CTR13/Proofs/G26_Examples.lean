import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G26_Social_Media

namespace CampCite.CTR13.Proofs.G26Examples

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

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG26_1 : CTRRecord :=
  { id := c "g26_1_site"
    ctrSection := .g26 .g26_1
    creators := [.organisation { name := c "Northbridge University" }]
    date := .published { year := 2024 }
    medium := some (c "SocialFeed")
    url := some (u "https://example.org/northbridge-feed")
    accessedDate := some { year := 2025, month := some 6, day := some 1 } }

theorem g26_1_social_site_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G26.format true .g26_1 recG26_1 none)) =
      [ (.plain, ch ["Northbridge University (2024) [SocialFeed]. ",
                     "Available at: https://example.org/northbridge-feed ",
                     "(Accessed: 1 June 2025)."]) ] := by decide

private def recG26_2_public : CTRRecord :=
  { id := c "g26_2_pub"
    ctrSection := .g26 .g26_2
    creators := [mkP "Sato" "K."]
    date := .published { year := 2024, month := some 6, day := some 21 }
    title := wt [.plainWord (c "Update"), .plainWord (c "from"), .plainWord (c "the"), .plainWord (c "field"), .plainWord (c "station")]
    medium := some (c "MicroBlog")
    url := some (u "https://example.org/posts/42")
    accessedDate := some { year := 2025, month := some 6, day := some 2 } }

theorem g26_2_public_post_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G26.format true .g26_2 recG26_2_public none)) =
      [ (.plain, ch ["Sato, K. (2024) 'Update from the field station' ",
                     "[MicroBlog] 21 June. ",
                     "Available at: https://example.org/posts/42 ",
                     "(Accessed: 2 June 2025)."]) ] := by decide

private def recG26_2_gated : CTRRecord :=
  { id := c "g26_2_gated"
    ctrSection := .g26 .g26_2
    creators := [.organisation { name := c "harbour-bot" }]
    date := .published { year := 2024, month := some 5, day := some 20 }
    title := wt [.plainWord (c "Survey"), .plainWord (c "checklist")]
    containerTitle := some { text := c "Hydrology group # field" }
    medium := some (c "ChatServer")
    eventDate := some (c "17:00")
    url := some (u "https://example.org/channels/101/202")
    accessedDate := some { year := 2025, month := some 6, day := some 3 } }

theorem g26_2_gated_channel_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G26.format true .g26_2 recG26_2_gated none)) =
      [ (.plain, ch ["harbour-bot (2024) 'Survey checklist', "]),
        (.italic, ch ["Hydrology group # field"]),
        (.plain, ch [" [ChatServer] 20 May, 17:00. ",
                     "Available at: https://example.org/channels/101/202 ",
                     "(Accessed: 3 June 2025)."]) ] := by decide

end CampCite.CTR13.Proofs.G26Examples
