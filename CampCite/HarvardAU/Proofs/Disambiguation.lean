import CampCite.HarvardAU.Plan

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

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

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def docYearSuffixes : HarvardAUDocument :=
  { records :=
      [ { id := c "d2", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (c "Beta"), .plainWord (c "waves")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d1", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .published { year := 2018 },
          title := { tokens := [.plainWord (c "Alpha"), .plainWord (c "waves")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d_nd2", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .noDate,
          title := { tokens := [.plainWord (c "Second"), .plainWord (c "notes")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") },
        { id := c "d_nd1", harvardSection := .unsw_book, creators := [p "Dawkins" "R."],
          date := .noDate,
          title := { tokens := [.plainWord (c "First"), .plainWord (c "notes")] },
          publisher := some (c "Harbour Press"), publisherPlace := some (c "Sydney") } ]
    clusters :=
      [ { id := c "cl_suf", mode := .parenthetical,
          items := [{ recordId := c "d2" }, { recordId := c "d_nd2" },
                    { recordId := c "d1" }, { recordId := c "d_nd1" }] } ] }

theorem unsw_year_suffix_determinism_and_collapse :
    ((planDocument docYearSuffixes).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
    some (ch ["(Dawkins 2018a, 2018b, n.d.a, n.d.b)"]) := rfl

private def docSameSurname : HarvardAUDocument :=
  { records :=
      [ { id := c "s_ja", harvardSection := .unsw_book, creators := [p "Smith" "J. A."],
          date := .published { year := 2021 },
          title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "winds")] },
          publisher := some (c "Fjord Press"), publisherPlace := some (c "Sydney") },
        { id := c "s_ak", harvardSection := .unsw_book, creators := [p "Smith" "A. K."],
          date := .published { year := 2019 },
          title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "currents")] },
          publisher := some (c "Fjord Press"), publisherPlace := some (c "Sydney") } ]
    clusters :=
      [ { id := c "c_par", mode := .parenthetical,
          items := [{ recordId := c "s_ja" }, { recordId := c "s_ak" }] },
        { id := c "c_nar", mode := .narrative,
          items := [{ recordId := c "s_ja" }, { recordId := c "s_ak" }] } ] }

theorem unsw_same_surname_spaced_initials :
    ((planDocument docSameSurname).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["(Smith, A K 2019; Smith, J A 2021)"], ch ["A K Smith (2019) and J A Smith (2021)"]] := rfl

private def docOrgAbbrev : HarvardAUDocument :=
  { records :=
      [ { id := c "org1", harvardSection := .unsw_report,
          creators := [.organisation { name := c "Australian Marine Institute", shortName := some (c "AMI") }],
          date := .published { year := 2023 },
          title := { tokens := [.plainWord (c "Reef"), .plainWord (c "census")] },
          publisher := some (c "Australian Marine Institute"), publisherPlace := some (c "Canberra") } ]
    clusters :=
      [ { id := c "o1", mode := .parenthetical, items := [{ recordId := c "org1" }] },
        { id := c "o2", mode := .parenthetical, items := [{ recordId := c "org1" }] },
        { id := c "o3", mode := .narrative, items := [{ recordId := c "org1" }] } ] }

theorem unsw_org_abbrev_first_vs_subsequent :
    ((planDocument docOrgAbbrev).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ch ["(Australian Marine Institute 2023)"], ch ["(AMI 2023)"], ch ["AMI (2023)"]] := rfl

private def docEtAlCutoff : HarvardAUDocument :=
  { records :=
      [ { id := c "a3", harvardSection := .unsw_journal,
          creators := [p "Larsen" "K.", p "Green" "M.", p "Withers" "P."],
          date := .published { year := 2022 },
          title := { tokens := [.plainWord (c "Three"), .plainWord (c "authors")] },
          containerTitle := some { text := c "Ocean Review" } },
        { id := c "a4", harvardSection := .unsw_journal,
          creators := [p "Leeder" "S. R.", p "Patel" "A.", p "Chen" "L.", p "Nolan" "E."],
          date := .published { year := 2023 },
          title := { tokens := [.plainWord (c "Four"), .plainWord (c "authors")] },
          containerTitle := some { text := c "Ocean Review" } } ]
    clusters :=
      [ { id := c "c3p", mode := .parenthetical, items := [{ recordId := c "a3" }] },
        { id := c "c3n", mode := .narrative, items := [{ recordId := c "a3" }] },
        { id := c "c4p", mode := .parenthetical, items := [{ recordId := c "a4" }] },
        { id := c "c4n", mode := .narrative, items := [{ recordId := c "a4" }] } ] }

theorem unsw_four_author_et_al_cutoff :
    ((planDocument docEtAlCutoff).renderedClusters.map (fun rc => rc.content.plainChars)) =
    [ ch ["(Larsen, Green & Withers 2022)"],
      ch ["Larsen, Green and Withers (2022)"],
      ch ["(Leeder et al. 2023)"],
      ch ["Leeder et al. (2023)"] ] := rfl

end CampCite.HarvardAU.Proofs
