import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Reference
import CampCite.CTR13.InText
import CampCite.CTR13.Sections.G02_Periodicals
import CampCite.CTR13.Sections.G07a_Lectures_VLE
import CampCite.CTR13.Sections.G11_EU_Legal

namespace CampCite.CTR13.Proofs

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

-- 1. Terminal DOI / URL punctuation invariants

private theorem getLast?_append_cons {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys).getLast? = (y :: ys).getLast? := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      change (r :: (rs ++ y :: ys)).getLast? = (y :: ys).getLast?
      exact ih

theorem terminalTrailingPunct_doi (xs : List RefSegment) (u : NormalizedUrl) :
    terminalTrailingPunct (xs ++ [.doi u]) = none := by
  unfold terminalTrailingPunct
  rw [getLast?_append_cons]
  rfl

theorem terminalTrailingPunct_url (xs : List RefSegment) (u : NormalizedUrl) :
    terminalTrailingPunct (xs ++ [.url u]) = none := by
  unfold terminalTrailingPunct
  rw [getLast?_append_cons]
  rfl

theorem terminalTrailingPunct_accessed (xs : List RefSegment) (d : PartialDate) :
    terminalTrailingPunct (xs ++ [.accessed d]) = some '.' := by
  unfold terminalTrailingPunct
  rw [getLast?_append_cons]
  rfl

theorem doi_segment_no_trailing_dot (u : NormalizedUrl) :
    endsWithDotChars (CleanText.append (ct " Available at: ") u.raw).chars = false := by
  change endsWithDotChars ((ct " Available at: ").chars ++ u.raw.chars) = false
  have hDot := u.noTrailingDot
  have hSch := u.validScheme
  generalize u.raw.chars = cs at hDot hSch ⊢
  cases cs with
  | nil => cases hSch
  | cons c rest =>
    unfold endsWithDotChars at hDot ⊢
    rw [getLast?_append_cons]
    exact hDot

-- 2. Personal author formatting invariants (no `&`, italic `et al.` in text, all authors in refs)

private theorem no_amp_append (a b : CleanText)
    (ha : !a.chars.contains '&' = true)
    (hb : !b.chars.contains '&' = true) :
    !(CleanText.append a b).chars.contains '&' = true := by
  simp only [CleanText.append, List.contains_append] at *
  simp_all

private theorem no_amp_go (prev : CleanText) (rest : List CleanText)
    (hp : !prev.chars.contains '&' = true)
    (hr : ∀ n ∈ rest, !n.chars.contains '&' = true) :
    !(FormatCommon.joinNamesAnd.go prev rest).chars.contains '&' = true := by
  induction rest generalizing prev with
  | nil => exact hp
  | cons x xs ih =>
    cases xs with
    | nil =>
      unfold FormatCommon.joinNamesAnd.go
      have hx := hr x (by simp)
      exact no_amp_append (CleanText.append (CleanText.append CleanText.empty prev) (ct " and ")) x
        (no_amp_append (CleanText.append CleanText.empty prev) (ct " and ")
          (no_amp_append CleanText.empty prev rfl hp) rfl) hx
    | cons y ys =>
      unfold FormatCommon.joinNamesAnd.go
      have hx := hr x (by simp)
      have hNext := no_amp_append (CleanText.append (CleanText.append CleanText.empty prev) (ct ", ")) x
        (no_amp_append (CleanText.append CleanText.empty prev) (ct ", ")
          (no_amp_append CleanText.empty prev rfl hp) rfl) hx
      exact ih _ hNext (fun n hn => hr n (List.mem_cons_of_mem x hn))

theorem joinNamesAnd_no_ampersand (ns : List CleanText)
    (hNoAmp : ∀ n ∈ ns, !n.chars.contains '&' = true) :
    !(joinNamesAnd ns).chars.contains '&' = true := by
  cases ns with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => exact hNoAmp a (by simp)
    | cons b more =>
      cases more with
      | nil =>
        unfold joinNamesAnd
        have ha := hNoAmp a (by simp)
        have hb := hNoAmp b (by simp)
        exact no_amp_append (CleanText.append (CleanText.append CleanText.empty a) (ct " and ")) b
          (no_amp_append (CleanText.append CleanText.empty a) (ct " and ")
            (no_amp_append CleanText.empty a rfl ha) rfl) hb
      | cons c cs =>
        unfold joinNamesAnd
        exact no_amp_go a (b :: c :: cs) (hNoAmp a (by simp))
          (fun n hn => hNoAmp n (List.mem_cons_of_mem a hn))

theorem formatInTextCreators_four_plus_has_italic_et_al
    (withInit : Bool) (c1 c2 c3 c4 : Contributor) (rest : List Contributor) :
    RefSegment.italic (ct "et al.") ∈ formatInTextCreators withInit (c1 :: c2 :: c3 :: c4 :: rest) := by
  simp [formatInTextCreators]

theorem formatRefCreators_listAll_no_et_al
    (c1 c2 c3 c4 : Contributor) (rest : List Contributor) :
    RefSegment.italic (ct "et al.") ∉ formatRefCreators true (c1 :: c2 :: c3 :: c4 :: rest) := by
  unfold formatRefCreators
  split
  . simp
  . simp only [↓reduceIte]
    cases leadRoleSuffix (c1 :: c2 :: c3 :: c4 :: rest) <;> simp

-- 3. Algebraic Locator / PageRange invariants

theorem numericRange_unelided_enDash (s f : Nat) :
    (Locator.numericRange s f).renderInText.chars =
      "pp. ".toList ++ (CleanText.ofNat s).chars ++ "–".toList ++ (CleanText.ofNat f).chars := by
  simp [Locator.renderInText, CleanText.concat, CleanText.append, CleanText.empty, CleanText.mkClean, enDashClean]

theorem articleNumber_renderInRef (n : CleanText) :
    (Locator.articleNumber n).renderInRef.chars = "article ".toList ++ n.chars := by
  rfl

-- 4. Title casing invariants

theorem workTitle_preserves_properNoun (isFirst : Bool) (w : CleanText) :
    Title.renderTokenSentence isFirst (.properNoun w) = w := rfl

theorem workTitle_preserves_acronym (isFirst : Bool) (w : CleanText) :
    Title.renderTokenSentence isFirst (.acronym w) = w := rfl

theorem workTitle_lowercases_noninitial_plainWord (w : CleanText) :
    Title.renderTokenSentence false (.plainWord w) = Title.lowerClean w := rfl

theorem containerTitle_preserves_verbatim (c : ContainerTitle) :
    c.render = c.text := rfl

-- 5. Normalized StyledText & noControlOrBiDi invariants

theorem renderSegments_isNormalized (segs : List RefSegment) :
    (FormatCommon.renderSegments segs).isNormalized = true :=
  StyledText.normalize_isNormalized _

theorem renderSegments_allClean (segs : List RefSegment) :
    (FormatCommon.renderSegments segs).allClean = true :=
  StyledText.allClean_of_runs _

theorem renderReference_isNormalized (listAll : Bool) (r : CTRRecord) (suf : Option Char) :
    (renderReference listAll r suf).isNormalized = true :=
  renderSegments_isNormalized _

theorem renderReference_allClean (listAll : Bool) (r : CTRRecord) (suf : Option Char) :
    (renderReference listAll r suf).allClean = true :=
  renderSegments_allClean _

theorem renderCluster_isNormalized (records : List CTRRecord) (clusters : List CitationCluster)
    (c : CitationCluster) :
    (InText.renderCluster records clusters c).content.isNormalized = true :=
  renderSegments_isNormalized _

theorem renderCluster_allClean (records : List CTRRecord) (clusters : List CitationCluster)
    (c : CitationCluster) :
    (InText.renderCluster records clusters c).content.allClean = true :=
  renderSegments_allClean _

private def synthAuthor : Contributor :=
  .person { surname := ct "Example", initials := ct "A." }

private def synthUrl : NormalizedUrl :=
  { raw := ct "https://example.org/survey"
    validScheme := rfl
    noTrailingDot := rfl }

private def synthNoAuthorNoTitleWeb : CTRRecord :=
  { id := ct "web_bare"
    ctrSection := .g24 .g24_5
    date := .published { year := 2024 }
    url := some synthUrl }

theorem e_web_page_url_fallback_synthetic :
    (InText.renderCluster [synthNoAuthorNoTitleWeb] []
      { id := ct "c_url", mode := .parenthetical, items := [{ recordId := ct "web_bare" }] }).content.plainChars =
    "(https://example.org/survey, 2024)".toList := rfl

private def synthEdition1 : CTRRecord :=
  { id := ct "ed1"
    ctrSection := .g01 .g1_1
    creators := [synthAuthor]
    date := .published { year := 2018 }
    title := { tokens := [.properNoun (ct "Sample"), .plainWord (ct "handbook")] } }

private def synthEdition2 : CTRRecord :=
  { id := ct "ed2"
    ctrSection := .g01 .g1_1
    creators := [synthAuthor]
    date := .published { year := 2023 }
    title := { tokens := [.properNoun (ct "Sample"), .plainWord (ct "handbook")] } }

theorem e_different_editions_same_work_synthetic :
    (InText.renderCluster [synthEdition1, synthEdition2] []
      { id := ct "c_ed", mode := .parenthetical
        items := [{ recordId := ct "ed2" }, { recordId := ct "ed1" }] }).content.plainChars =
    "(Example, 2018, 2023)".toList := rfl

private def synthOtherWork : CTRRecord :=
  { id := ct "w2"
    ctrSection := .g01 .g1_1
    creators := [synthAuthor]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (ct "Another"), .plainWord (ct "study")] } }

theorem e_multiple_sources_same_author_synthetic :
    (InText.renderCluster [synthEdition1, synthOtherWork] []
      { id := ct "c_multi", mode := .parenthetical
        items := [{ recordId := ct "w2" }, { recordId := ct "ed1" }] }).content.plainChars =
    "(Example, 2018; 2024)".toList := rfl

theorem f_non_roman_scripts_bracketed_translation (t : CleanText) (h : t.isEmpty = false) :
    translatedTitleSeg (some t) = [.plain (CleanText.concat [ct " [", t, ct "]"])] := by
  simp [translatedTitleSeg, bracketTag, h]

private def synthSmithJ : CTRRecord :=
  { id := ct "smith_j"
    ctrSection := .g01 .g1_1
    creators := [.person { surname := ct "Smith", initials := ct "J." }]
    date := .published { year := 2018 }
    title := { tokens := [.properNoun (ct "Sample"), .plainWord (ct "handbook")] } }

private def synthSmithA : CTRRecord :=
  { id := ct "smith_a"
    ctrSection := .g01 .g1_1
    creators := [.person { surname := ct "Smith", initials := ct "A." }]
    date := .published { year := 2023 }
    title := { tokens := [.properNoun (ct "Sample"), .plainWord (ct "handbook")] } }

theorem e_same_surname_diff_initials_no_collapse :
    (InText.renderCluster [synthSmithJ, synthSmithA] []
      { id := ct "c_smith", mode := .parenthetical
        items := [{ recordId := ct "smith_a" }, { recordId := ct "smith_j" }] }).content.plainChars =
    "(Smith, 2018; Smith, 2023)".toList := rfl

private def synthEmptyTitleNoUrlWeb : CTRRecord :=
  { id := ct "web_empty"
    ctrSection := .g24 .g24_5
    date := .published { year := 2024 } }

theorem e_empty_title_no_url_no_dangling_comma :
    (InText.renderCluster [synthEmptyTitleNoUrlWeb] []
      { id := ct "c_empty", mode := .parenthetical, items := [{ recordId := ct "web_empty" }] }).content.plainChars =
    "(2024)".toList := rfl

theorem e_narrative_empty_creator_no_leading_space :
    (InText.renderCluster [synthEmptyTitleNoUrlWeb] []
      { id := ct "c_empty_narr", mode := .narrative, items := [{ recordId := ct "web_empty" }] }).content.plainChars =
    "(2024)".toList := rfl

private def synthG7_1NoModule : CTRRecord :=
  { id := ct "g7_1_nomod"
    ctrSection := .g07 .g7_1
    creators := [.person { surname := ct "Park", initials := ct "S." }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (ct "Wave"), .plainWord (ct "mechanics")] }
    publisher := some (ct "Northbridge University") }

theorem g7_1_no_container_single_space :
    (renderSegments (Sections.G07a.format true .g7_1 synthG7_1NoModule none)).plainChars =
    "Park, S. (2024) 'Wave mechanics' [Lecture]. Northbridge University.".toList := rfl

private def synthG2_7NoDateLoc : CTRRecord :=
  { id := ct "g2_7_bare"
    ctrSection := .g02 .g2_7
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (ct "Brief"), .plainWord (ct "report")] }
    containerTitle := some { text := ct "Daily Example" } }

theorem g2_7_creatorless_no_double_punct :
    (renderSegments (Sections.G02.format true .g2_7 synthG2_7NoDateLoc none)).plainChars =
    "Daily Example (2024) 'Brief report'.".toList := rfl

private def synthG11_2NoIdNoContainer : CTRRecord :=
  { id := ct "g11_2_bare"
    ctrSection := .g11 .g11_2
    date := .published { year := 2024, month := some 5, day := some 15 }
    title := { tokens := [.plainWord (ct "Sample"), .plainWord (ct "directive")] } }

theorem g11_2_no_id_no_container_no_space_before_comma :
    (renderSegments (Sections.G11.format true .g11_2 synthG11_2NoIdNoContainer none)).plainChars =
    "'Sample directive' (2024), 15 May.".toList := rfl

end CampCite.CTR13.Proofs
