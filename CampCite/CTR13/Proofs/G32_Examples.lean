import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G32_Personal_Comms

namespace CampCite.CTR13.Proofs.G32Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def mkP (sur ini : String) (h1 : isCleanChars sur.toList = true := by decide)
    (h2 : isCleanChars ini.toList = true := by decide) : Contributor :=
  .person { surname := c sur h1, initials := c ini h2 }

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def recG32_email : CTRRecord :=
  { id := c "g32_email"
    ctrSection := .g32
    creators := [mkP "Nkosi" "T."]
    date := .published { year := 2024, month := some 8, day := some 14 }
    medium := some (c "Email")
    recipient := some (c "Alex Mercer") }

theorem g32_email_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G32.format true recG32_email none)) =
      [ (.plain, ch ["Nkosi, T. (2024) Email to Alex Mercer, 14 August."]) ] := rfl

private def recG32_conv : CTRRecord :=
  { id := c "g32_conv"
    ctrSection := .g32
    creators := [mkP "Nkosi" "T."]
    date := .published { year := 2024, month := some 1, day := some 25 }
    medium := some (c "Telephone conversation with")
    recipient := some (c "Alex Mercer") }

theorem g32_conversation_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G32.format true recG32_conv none)) =
      [ (.plain, ch ["Nkosi, T. (2024) Telephone conversation with Alex Mercer, 25 January."]) ] := rfl

end CampCite.CTR13.Proofs.G32Examples
