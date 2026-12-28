import CampCite.APA7.Plan

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

theorem suffixChar?_lt_26_isSome (i : Nat) (h : i < 26) :
    (suffixChar? i).isSome = true := by
  simp [suffixChar?, h]

theorem suffixChar?_ge_26_isNone (i : Nat) (h : i ≥ 26) :
    suffixChar? i = none := by
  have hNot : ¬(i < 26) := by omega
  simp [suffixChar?, hNot]

private theorem suffixChar_toNat (i : Nat) (h : i < 26) :
    (suffixChar i).toNat = 'a'.toNat + i := by
  match i, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl | 24, _ => rfl
  | 25, _ => rfl
  | n + 26, h => omega

theorem suffixChar_injective (i j : Nat) (hi : i < 26) (hj : j < 26)
    (hEq : suffixChar i = suffixChar j) : i = j := by
  have hNat : (suffixChar i).toNat = (suffixChar j).toNat := congrArg Char.toNat hEq
  rw [suffixChar_toNat i hi, suffixChar_toNat j hj] at hNat
  omega

/-- APA 7th §8.18: `clampEtAlCount` never leaves exactly one remaining author behind `et al.`. -/
theorem clampEtAlCount_never_one_remaining (n rawK : Nat) :
    clampEtAlCount n rawK = n ∨ clampEtAlCount n rawK + 1 < n := by
  unfold clampEtAlCount
  by_cases h : min n rawK + 1 >= n
  . left; simp [h]
  . right
    simp only [h, ↓reduceIte]
    omega

theorem clampEtAlCount_le (n rawK : Nat) :
    clampEtAlCount n rawK ≤ n := by
  unfold clampEtAlCount
  by_cases h : min n rawK + 1 >= n
  . simp [h]
  . simp only [h, ↓reduceIte]; omega

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def docLeadInitAcrossYears : APADocument :=
  { records :=
      [ { id := c "s1", apaSection := .ch10_2_book, creators := [p "Smith" "J."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "notes")] },
          publisher := some (c "Fjord Press") },
        { id := c "s2", apaSection := .ch10_2_book, creators := [p "Smith" "A."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Reef"), .plainWord (c "notes")] },
          publisher := some (c "Fjord Press") } ]
    clusters :=
      [ { id := c "cl", mode := .parenthetical,
          items := [{ recordId := c "s1" }, { recordId := c "s2" }] } ] }

theorem apa_lead_initials_across_years :
    ((planDocument docLeadInitAcrossYears).renderedClusters.head?.map
      (fun rc => rc.content.plainChars)) =
    some (ch ["(A. Smith, 2024; J. Smith, 2018)"]) := by decide

private def docEtAlCollisions : APADocument :=
  { records :=
      [ { id := c "e3a", apaSection := .ch10_1_journal,
          creators := [p "Nolan" "E.", p "Silva" "T.", p "Brooks" "H."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Alpha")] },
          containerTitle := some { text := c "Coastal Review" } },
        { id := c "e3b", apaSection := .ch10_1_journal,
          creators := [p "Nolan" "E.", p "Patel" "R.", p "Ortiz" "S."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Beta")] },
          containerTitle := some { text := c "Coastal Review" } },
        { id := c "e4a", apaSection := .ch10_1_journal,
          creators := [p "Kim" "D.", p "Sato" "K.", p "Lee" "M.", p "Park" "J."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Delta")] },
          containerTitle := some { text := c "Coastal Review" } },
        { id := c "e4b", apaSection := .ch10_1_journal,
          creators := [p "Kim" "D.", p "Chen" "L.", p "Wu" "P.", p "Zhao" "Q."],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Gamma")] },
          containerTitle := some { text := c "Coastal Review" } } ]
    clusters :=
      [ { id := c "c3", mode := .parenthetical, items := [{ recordId := c "e3a" }] },
        { id := c "c4", mode := .parenthetical, items := [{ recordId := c "e4a" }] } ] }

theorem apa_et_al_collision_expansion :
    ((planDocument docEtAlCollisions).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["(Nolan, Silva, & Brooks, 2024)"], ch ["(Kim, Sato, et al., 2024)"]] := by decide

private def docSuffixOrder : APADocument :=
  { records :=
      [ { id := c "b", apaSection := .ch10_2_book, creators := [p "Smith" "J."],
          date := .published { year := 2020 },
          title := { tokens := [.plainWord (c "Zonal"), .plainWord (c "drift")] },
          publisher := some (c "North Press") },
        { id := c "a", apaSection := .ch10_2_book, creators := [p "Smith" "J."],
          date := .published { year := 2020 },
          title := { tokens := [.plainWord (c "Alpha"), .plainWord (c "drift")] },
          publisher := some (c "North Press") } ]
    clusters :=
      [ { id := c "cl", mode := .parenthetical,
          items := [{ recordId := c "b" }, { recordId := c "a" }] } ] }

theorem apa_suffix_alphabetical_order :
    ((planDocument docSuffixOrder).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (ch ["(Smith, 2020a, 2020b)"]) := by decide

private def docGroupAbbrev : APADocument :=
  { records :=
      [ { id := c "g1", apaSection := .ch10_2_book,
          creators := [.organisation { name := c "World Health Organization", shortName := some (c "WHO") }],
          date := .published { year := 2024 },
          title := { tokens := [.plainWord (c "Health"), .plainWord (c "report")] },
          publisher := some (c "World Health Organization") } ]
    clusters :=
      [ { id := c "n1", mode := .narrative, items := [{ recordId := c "g1" }] },
        { id := c "n2", mode := .narrative, items := [{ recordId := c "g1" }] } ] }

theorem apa_group_abbrev_narrative_intro_and_subsequent :
    ((planDocument docGroupAbbrev).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["World Health Organization (WHO, 2024)"], ch ["WHO (2024)"]] := by decide

private def docNoAuthorShorten : APADocument :=
  { records :=
      [ { id := c "na1", apaSection := .ch10_1_journal,
          date := .published { year := 2024 },
          title := { tokens :=
            [.plainWord (c "Long"), .plainWord (c "study"), .plainWord (c "of"),
             .plainWord (c "ocean"), .plainWord (c "wave"), .plainWord (c "dynamics"),
             .punct (c ":"), .plainWord (c "A"), .plainWord (c "survey")] },
          containerTitle := some { text := c "Ocean Review" } } ]
    clusters :=
      [ { id := c "cl", mode := .parenthetical, items := [{ recordId := c "na1" }] } ] }

theorem apa_no_author_title_shortening :
    ((planDocument docNoAuthorShorten).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (ch ["(\"Long Study of Ocean,\" 2024)"]) := by decide

end CampCite.APA7.Proofs
