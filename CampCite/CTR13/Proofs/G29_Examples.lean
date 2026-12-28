import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G29_Unpublished

namespace CampCite.CTR13.Proofs.G29Examples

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

private def recG29_person : CTRRecord :=
  { id := c "g29_person"
    ctrSection := .g29
    creators := [mkP "Patel" "R."]
    date := .published { year := 2024 }
    title := wt [.plainWord (c "Minutes"), .plainWord (c "of"), .plainWord (c "safety"), .plainWord (c "committee"), .plainWord (c "14"), .properNoun (c "March"), .plainWord (c "2024")]
    publisher := some (c "Northern Clinic Trust")
    venue := some (c "Oakfield") }

theorem g29_unpublished_person_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G29.format true recG29_person none)) =
      [ (.plain, ch ["Patel, R. (2024) ",
                     "'Minutes of safety committee 14 March 2024'. ",
                     "Northern Clinic Trust, Oakfield. Unpublished."]) ] := by decide

private def recG29_org : CTRRecord :=
  { id := c "g29_org"
    ctrSection := .g29
    creators := [.organisation { name := c "Estates Planning Group" }]
    date := .published { year := 2023 }
    title := wt [.plainWord (c "Campus"), .plainWord (c "plan"), .plainWord (c "2023-2028")]
    publisher := some (c "Northbridge University") }

theorem g29_unpublished_org_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G29.format true recG29_org none)) =
      [ (.plain, ch ["Estates Planning Group (2023) 'Campus plan 2023-2028'. Northbridge University. Unpublished."]) ] := rfl

end CampCite.CTR13.Proofs.G29Examples
