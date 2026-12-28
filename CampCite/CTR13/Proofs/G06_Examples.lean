import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G06_Interviews

namespace CampCite.CTR13.Proofs.G06Examples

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

-- G6 Titled newspaper interview
private def recG6_news : CTRRecord :=
  { id := c "g6_news"
    ctrSection := .g06
    creators := [mkP "Diaz" "N."]
    date := .published { year := 2023, month := some 9, day := some 25 }
    title := { tokens := [.plainWord (c "Designing"), .plainWord (c "public"), .plainWord (c "piers")] }
    recipient := some (c "Nadia Diaz")
    description := some (c "G. Patel")
    containerTitle := some { text := c "Dockside News" }
    url := some (u "https://example.org/interviews/diaz")
    accessedDate := some { year := 2024, month := some 5, day := some 8 } }

theorem g6_news_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G06.format true recG6_news none)) =
      [ (.plain, ch ["Diaz, N. (2023) 'Designing public piers'. Interview with Nadia Diaz. Interview by G. Patel for "]),
        (.italic, ch ["Dockside News"]),
        (.plain, ch [", 25 September. Available at: https://example.org/interviews/diaz (Accessed: 8 May 2024)."]) ] := rfl

-- G6 Broadcast TV interview (no title)
private def recG6_tv : CTRRecord :=
  { id := c "g6_tv"
    ctrSection := .g06
    creators := [mkP "Holt" "M."]
    date := .published { year := 2024, month := some 6, day := some 6 }
    description := some (c "Samira Khan")
    containerTitle := some { text := c "Evening Briefing" }
    publisher := some (c "Channel Nine Television") }

theorem g6_tv_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G06.format true recG6_tv none)) =
      [ (.plain, ch ["Holt, M. (2024) Interviewed by Samira Khan for "]),
        (.italic, ch ["Evening Briefing"]),
        (.plain, ch [", Channel Nine Television, 6 June."]) ] := rfl

end CampCite.CTR13.Proofs.G06Examples
