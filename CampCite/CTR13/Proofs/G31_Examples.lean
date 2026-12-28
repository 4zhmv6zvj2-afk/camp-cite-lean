import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G31_Confidential

namespace CampCite.CTR13.Proofs.G31Examples

open CampCite.Core
open CampCite.CTR13

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def runsSpec (st : StyledText) : List (TextStyle × List Char) :=
  st.map (fun r => (r.style, r.text.chars))

private def wt (words : List TitleToken) : WorkTitle := { tokens := words }

private def recG31 : CTRRecord :=
  { id := c "g31_conf"
    ctrSection := .g31
    creators := [.organisation { name := c "Placement clinic" }]
    date := .published { year := 2024 }
    title := wt [.properNoun (c "[Placement clinic]"), .plainWord (c "intake"), .plainWord (c "checklist"), .plainWord (c "for"), .plainWord (c "outpatients")]
    venue := some (c "Oakfield")
    publisher := some (c "Placement clinic") }

theorem g31_confidential_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G31.format true recG31 none)) =
      [ (.plain, ch ["[Placement clinic] (2024) "]),
        (.italic, ch ["[Placement clinic] intake checklist for outpatients"]),
        (.plain, ch [". Oakfield: [Placement clinic]. Unpublished."]) ] := rfl

end CampCite.CTR13.Proofs.G31Examples
