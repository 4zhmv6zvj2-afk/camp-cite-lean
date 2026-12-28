import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G28_Archives

namespace CampCite.CTR13.Proofs.G28Examples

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

private def recG28_1_auth : CTRRecord :=
  { id := c "g28_1_auth"
    ctrSection := .g28 .g28_1
    creators := [mkP "Vance" "E."]
    date := .published { year := 1812, month := some 6, day := some 18 }
    title := wt [.plainWord (c "Letter"), .plainWord (c "to"), .properNoun (c "Arthur"), .properNoun (c "Bell")]
    collectionName := some (c "Bell Papers 41 A2/7")
    venue := some (c "County Archives, Oakfield") }

theorem g28_1_authored_manuscript_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G28.format true .g28_1 recG28_1_auth none)) =
      [ (.plain, ch ["Vance, E. (1812) "]),
        (.italic, ch ["Letter to Arthur Bell"]),
        (.plain, ch [", 18 June. Bell Papers 41 A2/7, County Archives, Oakfield."]) ] := rfl

private def recG28_1_anon : CTRRecord :=
  { id := c "g28_1_anon"
    ctrSection := .g28 .g28_1
    date := .published { year := 1824 }
    title := wt [.properNoun (c "Oakfield"), .plainWord (c "ledger")]
    collectionName := some (c "Bell Papers")
    identifier := some (c "41 A9")
    venue := some (c "County Archives, Oakfield") }

theorem g28_1_anon_manuscript_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G28.format true .g28_1 recG28_1_anon none)) =
      [ (.italic, ch ["Oakfield ledger"]),
        (.plain, ch [" (1824) Bell Papers, 41 A9, County Archives, Oakfield."]) ] := rfl

private def recG28_2 : CTRRecord :=
  { id := c "g28_2_coll"
    ctrSection := .g28 .g28_2
    venue := some (c "Civic Library")
    collectionName := some (c "Alder MS") }

theorem g28_2_collection_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G28.format true .g28_2 recG28_2 none)) =
      [ (.plain, ch ["Civic Library, Alder MS."]) ] := rfl

private def recG28_3 : CTRRecord :=
  { id := c "g28_3_dig"
    ctrSection := .g28 .g28_3
    date := .published { year := 1604, month := some 5, day := some 1 }
    title := wt [.plainWord (c "Council"), .plainWord (c "memo"), .plainWord (c "at"), .properNoun (c "Oakfield")]
    containerTitle := some { text := c "Harbour Papers, Series II, vol. 4(1), p. 88" }
    identifier := some (c "Document Ref.: HP 14/02 f.3")
    collectionName := some (c "Historical Papers Online")
    accessedDate := some { year := 2025, month := some 6, day := some 8 } }

theorem g28_3_digital_manuscript_reference :
    runsSpec (FormatCommon.renderSegments (Sections.G28.format true .g28_3 recG28_3 none)) =
      [ (.italic, ch ["Council memo at Oakfield"]),
        (.plain, ch [" (1604) 1 May. ",
                     "Harbour Papers, Series II, vol. 4(1), p. 88. ",
                     "Document Ref.: HP 14/02 f.3. ",
                     "Available at: Historical Papers Online ",
                     "(Accessed: 8 June 2025)."]) ] := by decide

theorem g28_4_unsupported_empty :
    Sections.G28.format true .g28_4 recG28_1_auth none = [] := rfl

end CampCite.CTR13.Proofs.G28Examples
