import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G30_Student_Assignments

namespace CampCite.CTR13.Proofs.G30Examples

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

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG30 : CTRRecord :=
  { id := c "g30_essay"
    ctrSection := .g30
    creators := [mkP "Kowalski" "M."]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Evaluation"), .plainWord (c "of"), .plainWord (c "urban"), .plainWord (c "cycle"), .plainWord (c "corridors")]
    containerTitle := some { text := c "CIV204, BEng Civil engineering" }
    publisher := some (c "Northbridge University") }

theorem g30_student_assignment_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G30.format true recG30 none)) =
      [ (.plain, ch ["Kowalski, M. (2024) 'Evaluation of urban cycle corridors'. Assignment for "]),
        (.italic, ch ["CIV204, BEng Civil engineering"]),
        (.plain, ch [", Northbridge University. Unpublished."]) ] := rfl

end CampCite.CTR13.Proofs.G30Examples
