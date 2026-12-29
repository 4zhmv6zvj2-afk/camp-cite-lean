import CampCite.Core
import CampCite.CTR13
import CampCite.Export

namespace Tests.HardeningInText

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"HardeningInText FAIL: {label}"

private def planFromJson (label : String) (raw : String) : IO DocumentPlan := do
  match decodeDocumentJson defaultBounds raw with
  | .ok doc => pure (planDocument doc)
  | .error e =>
    throw <| IO.userError s!"HardeningInText FAIL ({label}): decode error {wireErrorCode e}"

private def clPlain (plan : DocumentPlan) (cid : String) : String :=
  match plan.renderedClusters.find? (fun c => c.id.val == cid) with
  | some c => c.content.plainText
  | none => ""

private def bibPlain (plan : DocumentPlan) (rid : String) : String :=
  match plan.bibliography.find? (fun e => e.recordId.val == rid) with
  | some e => e.content.plainText
  | none => ""

private def bibIds (plan : DocumentPlan) : List String :=
  plan.bibliography.map (fun e => e.recordId.val)

private def hasDiag (plan : DocumentPlan) (code : String) : Bool :=
  plan.diagnostics.any (fun d => d.code.val == code)

private def checkItx01To03 : IO Unit := do
  -- ITX-01: published vs advanceOnline collide for both year-suffix and lead-initial
  let raw1 := "{\"records\":[{\"id\":\"p1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}]},{\"id\":\"p2\",\"section\":\"G2.2\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"advance_online\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Tide\"}],\"containerTitle\":\"Baltic Review\",\"doi\":\"https://doi.org/10.5555/ex.2024\"},{\"id\":\"k1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"One\"}]},{\"id\":\"k2\",\"section\":\"G2.2\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"J.\"}],\"date\":{\"status\":\"advance_online\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Two\"}],\"containerTitle\":\"Baltic Review\",\"doi\":\"https://doi.org/10.5555/ex.2025\"}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"p1\"}]},{\"id\":\"c2\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"p2\"}]},{\"id\":\"ck\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"k1\"},{\"recordId\":\"k2\"}]}]}"
  let p1 ← planFromJson "ITX-01" raw1
  assertTrue "ITX-01a pub vs advanceOnline suffixes" (clPlain p1 "c1" == "(Okafor, 2024a)" && clPlain p1 "c2" == "(Okafor, 2024b)")
  assertTrue "ITX-01b pub vs advanceOnline initials" (clPlain p1 "ck" == "(A. Kowalski, 2024; J. Kowalski, 2024)")
  -- ITX-02: spaced suffixes on noDate/inPress/forthcoming
  let raw2 := "{\"records\":[{\"id\":\"n1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"no_date\"},\"title\":[{\"kind\":\"plainWord\",\"text\":\"A\"}]},{\"id\":\"n2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"no_date\"},\"title\":[{\"kind\":\"plainWord\",\"text\":\"B\"}]},{\"id\":\"i1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"in_press\"},\"title\":[{\"kind\":\"plainWord\",\"text\":\"A\"}]},{\"id\":\"i2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"in_press\"},\"title\":[{\"kind\":\"plainWord\",\"text\":\"B\"}]}],\"clusters\":[{\"id\":\"cn\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"n1\"},{\"recordId\":\"n2\"}]},{\"id\":\"ci\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"i1\"},{\"recordId\":\"i2\"}]}]}"
  let p2 ← planFromJson "ITX-02" raw2
  assertTrue "ITX-02 no date a/b" (clPlain p2 "cn" == "(Okafor, no date a; Okafor, no date b)")
  assertTrue "ITX-02 in press a/b" (clPlain p2 "ci" == "(Sato, in press a; Sato, in press b)")
  -- ITX-03: 2024a cited first precedes 2024b in bibliography even with later co-author/title (et al. group)
  let raw3 := "{\"listAllAuthorsInRefs\":false,\"records\":[{\"id\":\"wz\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Vargas\",\"initials\":\"H.\"},{\"kind\":\"person\",\"surname\":\"Zeta\",\"initials\":\"Z.\"},{\"kind\":\"person\",\"surname\":\"Yates\",\"initials\":\"Y.\"},{\"kind\":\"person\",\"surname\":\"Xu\",\"initials\":\"X.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Zebra\"}]},{\"id\":\"wa\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Vargas\",\"initials\":\"H.\"},{\"kind\":\"person\",\"surname\":\"Adams\",\"initials\":\"A.\"},{\"kind\":\"person\",\"surname\":\"Baker\",\"initials\":\"B.\"},{\"kind\":\"person\",\"surname\":\"Clark\",\"initials\":\"C.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Alpha\"}]}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"wz\"}]},{\"id\":\"c2\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"wa\"}]}]}"
  let p3 ← planFromJson "ITX-03" raw3
  assertTrue "ITX-03 bib order matches a/b suffix" (bibIds p3 == ["wz", "wa"])

private def checkItx04To07 : IO Unit := do
  -- ITX-04: multi-work cluster sorts by in-text creator key (article-stripped org + creatorless title)
  let raw4 := "{\"records\":[{\"id\":\"org\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"The World Ocean Lab\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Report\"}]},{\"id\":\"p1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Upton\",\"initials\":\"B.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Note\"}]},{\"id\":\"t1\",\"section\":\"G1.1\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Alpha\"},{\"kind\":\"plainWord\",\"text\":\"atlas\"}]}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"org\"},{\"recordId\":\"p1\"},{\"recordId\":\"t1\"}]}]}"
  let p4 ← planFromJson "ITX-04" raw4
  assertTrue "ITX-04 cluster sort order" (clPlain p4 "c1" == "(Alpha atlas, 2024; Upton, 2024; The World Ocean Lab, 2024)")
  -- ITX-05: preserve lead initial + collapse consecutive same-year suffix runs
  let raw5 := "{\"records\":[{\"id\":\"k18\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"J.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2018}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Old\"}]},{\"id\":\"kj24\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"J.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"New\"}]},{\"id\":\"kz24\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"Z.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Other\"}]},{\"id\":\"o20\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2020}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"One\"}]},{\"id\":\"o24a\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Two\"}]},{\"id\":\"o24b\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Three\"}]}],\"clusters\":[{\"id\":\"ck\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"k18\"},{\"recordId\":\"kj24\"},{\"recordId\":\"kz24\"}]},{\"id\":\"co\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"o20\"},{\"recordId\":\"o24a\"},{\"recordId\":\"o24b\"}]}]}"
  let p5 ← planFromJson "ITX-05" raw5
  assertTrue "ITX-05a keeps lead initial" (clPlain p5 "ck" == "(Kowalski, 2018; J. Kowalski, 2024; Z. Kowalski, 2024)")
  assertTrue "ITX-05b collapses same-year suffix run" (clPlain p5 "co" == "(Okafor, 2020; 2024a; 2024b)")
  -- ITX-06: secondary cited-in + primary assign a/b in reading order
  let raw6 := "{\"records\":[{\"id\":\"orig\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Haddad\",\"initials\":\"N.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":1991}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Base\"}],\"inTextOnly\":true},{\"id\":\"s1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Vargas\",\"initials\":\"H.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Later\"}]},{\"id\":\"s2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Vargas\",\"initials\":\"H.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"First\"}]}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"s1\"},{\"recordId\":\"orig\",\"secondaryOf\":\"s2\",\"locator\":{\"kind\":\"single\",\"page\":14}}]}]}"
  let p6 ← planFromJson "ITX-06" raw6
  assertTrue "ITX-06 reading order a before b" (clPlain p6 "c1" == "(Haddad, 1991, cited in Vargas, 2024a, p. 14; Vargas, 2024b)")
  -- ITX-07: G2.7 container-led & distinct untitled G24.5 URLs don't collide
  let raw7 := "{\"records\":[{\"id\":\"n1\",\"section\":\"G2.7\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Brief\"}],\"containerTitle\":\"Baltic Herald\"},{\"id\":\"u1\",\"section\":\"G24.5\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"url\":\"https://example.org/north\"},{\"id\":\"u2\",\"section\":\"G24.5\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"url\":\"https://example.org/south\"}],\"clusters\":[{\"id\":\"cn\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"n1\"}]},{\"id\":\"cu\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"u1\"},{\"recordId\":\"u2\"}]}]}"
  let p7 ← planFromJson "ITX-07" raw7
  assertTrue "ITX-07a G2.7 cites containerTitle" (clPlain p7 "cn" == "(Baltic Herald, 2024)")
  assertTrue "ITX-07b distinct untitled URLs no a/b" (clPlain p7 "cu" == "(https://example.org/north, 2024; https://example.org/south, 2024)")

private def checkItx08To12 : IO Unit := do
  -- ITX-08 & ITX-16: structural surname sort + ligature/sharp-s expansion
  let raw8 := "{\"records\":[{\"id\":\"r_ob\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"O'Brien\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"T\"}]},{\"id\":\"r_oa\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Oakley\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"T\"}]},{\"id\":\"r_o\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"O\",\"initials\":\"Z.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"T\"}]},{\"id\":\"r_gs\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Groß\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"T\"}]},{\"id\":\"r_gz\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Groz\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"T\"}]}]}"
  let p8 ← planFromJson "ITX-08/16" raw8
  assertTrue "ITX-08/16 sort order" (bibIds p8 == ["r_gs", "r_gz", "r_o", "r_oa", "r_ob"])
  -- ITX-09 & ITX-10: invalid locators, roman en-dash, single-item range list, empty cluster
  let raw9 := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Harbour\"}]}],\"clusters\":[{\"id\":\"c_bad\",\"mode\":\"quote\",\"items\":[{\"recordId\":\"r1\",\"locator\":{\"kind\":\"numericRange\",\"start\":20,\"finish\":10}}]},{\"id\":\"c_rom\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"r1\",\"locator\":{\"kind\":\"roman\",\"value\":\"iv-ix\"}}]},{\"id\":\"c_lst\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"r1\",\"locator\":{\"kind\":\"list\",\"pages\":[\"12-15\"]}}]},{\"id\":\"c_emp\",\"mode\":\"parenthetical\",\"items\":[]}]}"
  let p9 ← planFromJson "ITX-09/10" raw9
  assertTrue "ITX-09 INVALID_LOCATOR + QUOTE_MISSING_LOCATOR" (hasDiag p9 "INVALID_LOCATOR" && hasDiag p9 "QUOTE_MISSING_LOCATOR")
  assertTrue "ITX-09 roman en-dash" (clPlain p9 "c_rom" == "(Okafor, 2024, pp. iv–ix)")
  assertTrue "ITX-09 list range pp." (clPlain p9 "c_lst" == "(Okafor, 2024, pp. 12–15)")
  assertTrue "ITX-10 EMPTY_CLUSTER & empty text" (hasDiag p9 "EMPTY_CLUSTER" && clPlain p9 "c_emp" == "")
  -- ITX-11 & ITX-12: org shortName introduction + prefix/suffix spacing + multi-item narrative
  let raw11 := "{\"records\":[{\"id\":\"org1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Nordic Maritime Council\",\"shortName\":\"NMC\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Plan\"}]},{\"id\":\"o20\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2020}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"A\"}]},{\"id\":\"o24\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"B\"}]}],\"clusters\":[{\"id\":\"co1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"org1\"}]},{\"id\":\"co2\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"org1\"}]},{\"id\":\"cps\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"o20\",\"prefixText\":\"see\",\"suffixText\":\"for details\"}]},{\"id\":\"cnar\",\"mode\":\"narrative\",\"items\":[{\"recordId\":\"o20\"},{\"recordId\":\"o24\"}]}]}"
  let p11 ← planFromJson "ITX-11/12" raw11
  assertTrue "ITX-11 shortName first+subsequent" (clPlain p11 "co1" == "(Nordic Maritime Council (NMC), 2024)" && clPlain p11 "co2" == "(NMC, 2024)")
  assertTrue "ITX-12a prefix/suffix spacing" (clPlain p11 "cps" == "(see Okafor, 2020 for details)")
  assertTrue "ITX-12b multi-item narrative" (clPlain p11 "cnar" == "Okafor (2020; 2024)")

private def checkItx13To18 : IO Unit := do
  -- ITX-13 & ITX-14: demoted dropping particles omitted in-text (CTR G1.8); non-dropping particles in surname preserved; symmetric inTextOnly initials
  let raw13 := "{\"records\":[{\"id\":\"dv\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Berg\",\"initials\":\"A.\",\"particle\":\"de\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"A\"}]},{\"id\":\"vv\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Berg\",\"initials\":\"A.\",\"particle\":\"van\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"B\"}]},{\"id\":\"nd1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"de Berg\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"E\"}]},{\"id\":\"nd2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"van Berg\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"F\"}]},{\"id\":\"it1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Moreau\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"C\"}],\"inTextOnly\":true},{\"id\":\"it2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Moreau\",\"initials\":\"J.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"D\"}]}],\"clusters\":[{\"id\":\"cp\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"dv\"},{\"recordId\":\"vv\"}]},{\"id\":\"cnd\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"nd1\"},{\"recordId\":\"nd2\"}]},{\"id\":\"ci\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"it1\"},{\"recordId\":\"it2\"}]}]}"
  let p13 ← planFromJson "ITX-13/14" raw13
  assertTrue "ITX-13a demoted particle omitted in-text with a/b" (clPlain p13 "cp" == "(Berg, 2024a; Berg, 2024b)")
  assertTrue "ITX-13b non-dropping particle in surname preserved" (clPlain p13 "cnd" == "(de Berg, 2024; van Berg, 2024)")
  assertTrue "ITX-14 symmetric inTextOnly initials" (clPlain p13 "ci" == "(A. Moreau, 2024; J. Moreau, 2024)")
  -- ITX-19: CTR 13th G10.5 Acts omit repeated year in-text when year is embedded in title
  let raw19 := "{\"records\":[{\"id\":\"act1\",\"section\":\"G10.5\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2008}},\"title\":[{\"kind\":\"properNoun\",\"text\":\"Climate\"},{\"kind\":\"properNoun\",\"text\":\"Action\"},{\"kind\":\"properNoun\",\"text\":\"Act\"},{\"kind\":\"properNoun\",\"text\":\"2008\"}],\"identifier\":\"c. 27\"}],\"clusters\":[{\"id\":\"ca1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"act1\"}]},{\"id\":\"ca2\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"act1\",\"locator\":{\"kind\":\"statute\",\"pinpoint\":\"s. 15\"}}]},{\"id\":\"ca3\",\"mode\":\"narrative\",\"items\":[{\"recordId\":\"act1\"}]},{\"id\":\"ca4\",\"mode\":\"narrative\",\"items\":[{\"recordId\":\"act1\",\"locator\":{\"kind\":\"statute\",\"pinpoint\":\"s. 15\"}}]}]}"
  let p19 ← planFromJson "ITX-19" raw19
  assertTrue "ITX-19a Act parenthetical omits repeated year" (clPlain p19 "ca1" == "(Climate Action Act 2008)")
  assertTrue "ITX-19b Act parenthetical with locator" (clPlain p19 "ca2" == "(Climate Action Act 2008, s. 15)")
  assertTrue "ITX-19c Act narrative omits repeated year" (clPlain p19 "ca3" == "Climate Action Act 2008")
  assertTrue "ITX-19d Act narrative with locator" (clPlain p19 "ca4" == "Climate Action Act 2008 (s. 15)")
  -- ITX-15: 28 same-author same-year works emit TOO_MANY_SAME_YEAR_WORKS & no duplicate 2024z
  let rec mk28 (n : Nat) : List String :=
    match n with
    | 0 => []
    | k + 1 =>
      let idx := 28 - k
      let s := "{\"id\":\"m" ++ toString idx ++ "\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Novotny\",\"initials\":\"P.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Work" ++ toString idx ++ "\"}]}"
      s :: mk28 k
  let p15 ← planFromJson "ITX-15" ("{\"records\":[" ++ String.intercalate "," (mk28 28) ++ "]}")
  let zCount := (p15.bibliography.filter (fun e => (e.content.plainText.splitOn "(2024z)").length > 1)).length
  let firstBib := (p15.bibliography.head?.map (fun e => e.content.plainText)).getD ""
  assertTrue "ITX-15 TOO_MANY_SAME_YEAR_WORKS & single 2024z & a first"
    (hasDiag p15 "TOO_MANY_SAME_YEAR_WORKS" && zCount == 1 && (firstBib.splitOn "(2024a)").length > 1)
  -- Phase 3 Unicode whitespace & NBSP collation/in-text symmetry
  let rawWs := "{\"records\":[{\"id\":\"u1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"\\u2003\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"\\u2003\"}]},{\"id\":\"n1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"M.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"One\"}]},{\"id\":\"n2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"\\u00a0Kowalski\",\"initials\":\"M.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Two\"}]}],\"clusters\":[{\"id\":\"cn\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"n1\"},{\"recordId\":\"n2\"}]}]}"
  let pWs ← planFromJson "Unicode whitespace & NBSP" rawWs
  assertTrue "U+2003 blank creator & title flagged" (hasDiag pWs "EMPTY_CREATOR_NAME" && hasDiag pWs "MISSING_TITLE")
  assertTrue "NBSP surname collides & trims in-text" (clPlain pWs "cn" == "(Kowalski, 2024a; Kowalski, 2024b)")
  -- ITX-17: 4+ mixed-role listAll=false uses et al.; org + person editor keeps (ed.)
  let raw17 := "{\"listAllAuthorsInRefs\":false,\"records\":[{\"id\":\"mx\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Alvarez\",\"initials\":\"A.\"},{\"kind\":\"person\",\"surname\":\"Bergman\",\"initials\":\"B.\",\"role\":\"editor\"},{\"kind\":\"person\",\"surname\":\"Haddad\",\"initials\":\"H.\"},{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"S.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Mixed\"}]},{\"id\":\"oe\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord Council\"},{\"kind\":\"person\",\"surname\":\"Lindqvist\",\"initials\":\"S.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Joint\"}]}]}"
  let p17 ← planFromJson "ITX-17" raw17
  assertTrue "ITX-17 mixed 4+ uses et al." (bibPlain p17 "mx" == "Alvarez, A. et al. (2024) Mixed.")
  assertTrue "ITX-17 org + person editor keeps (ed.)" (bibPlain p17 "oe" == "Fjord Council and Lindqvist, S. (ed.) (2024) Joint.")
  -- ITX-18: self-referential secondaryOf + date range endYear tie-breaker
  let raw18 := "{\"records\":[{\"id\":\"d1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2020}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"One\"}]},{\"id\":\"d2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2020,\"endYear\":2022}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Span\"}]}],\"clusters\":[{\"id\":\"cself\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"d1\",\"secondaryOf\":\"d1\"}]},{\"id\":\"crng\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"d2\"},{\"recordId\":\"d1\"}]}]}"
  let p18 ← planFromJson "ITX-18" raw18
  assertTrue "ITX-18 SELF_SECONDARY_REFERENCE" (hasDiag p18 "SELF_SECONDARY_REFERENCE")
  assertTrue "ITX-18 range endYear tie-breaker" (clPlain p18 "crng" == "(Sato, 2020; 2020–2022)")

  -- ITX-20: generational suffix rendered in References & editor clauses, omitted in-text; blank suffix ignored
  let raw20 := "{\"records\":[{\"id\":\"s1\",\"section\":\"G1.14b\",\"creators\":[{\"kind\":\"person\",\"surname\":\"King\",\"initials\":\"M.L.\",\"suffix\":\"Jr.\"},{\"kind\":\"person\",\"surname\":\"Doe\",\"initials\":\"J.\",\"suffix\":\"   \"}],\"editors\":[{\"kind\":\"person\",\"surname\":\"Smith\",\"initials\":\"J.\",\"suffix\":\"Jr.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Civic\"}],\"publisher\":\"Harbour Press\"},{\"id\":\"s2\",\"section\":\"G1.6\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Brown\",\"initials\":\"A.\",\"suffix\":\"III\"}],\"editors\":[{\"kind\":\"person\",\"surname\":\"Smith\",\"initials\":\"J.\",\"suffix\":\"Jr.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Dock\"}],\"containerTitle\":\"Harbour Studies\",\"publisher\":\"Harbour Press\",\"locator\":{\"kind\":\"numericRange\",\"start\":10,\"finish\":22}}],\"clusters\":[{\"id\":\"c20\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"s1\"}]}]}"
  let p20 ← planFromJson "ITX-20" raw20
  assertTrue "ITX-20a suffix omitted in-text" (clPlain p20 "c20" == "(King and Doe, 2024)")
  assertTrue "ITX-20b suffix in ref + editedBy, blank suffix omitted"
    (bibPlain p20 "s1" == "King, M.L., Jr. and Doe, J. (2024) Civic. Edited by J. Smith, Jr. Harbour Press.")
  assertTrue "ITX-20c suffix in G1.6 chapter + in-book editor"
    (bibPlain p20 "s2" == "Brown, A., III (2024) 'Dock', in J. Smith, Jr. (ed.), Harbour Studies. Harbour Press, pp. 10–22.")

private def checkTitleCapitalization : IO Unit := do
  assertTrue "Title.capitalizeClean (Alpha" ((Title.capitalizeClean (CleanText.mkClean "(Alpha")).val == "(Alpha")
  assertTrue "Title.capitalizeClean [BETA" ((Title.capitalizeClean (CleanText.mkClean "[BETA")).val == "[Beta")
  assertTrue "Title.capitalizeClean WORLD" ((Title.capitalizeClean (CleanText.mkClean "WORLD")).val == "World")
  assertTrue "Title.capitalizeClean {gamma" ((Title.capitalizeClean (CleanText.mkClean "{gamma")).val == "{Gamma")
  assertTrue "Title.capitalizeClean quotes" (
    (Title.capitalizeClean (CleanText.mkClean "'delta")).val == "'Delta" &&
    (Title.capitalizeClean (CleanText.mkClean "\"epsilon")).val == "\"Epsilon" &&
    (Title.capitalizeClean (CleanText.mkClean "“zeta")).val == "“Zeta" &&
    (Title.capitalizeClean (CleanText.mkClean "‘eta")).val == "‘Eta")
  let wt : WorkTitle :=
    { tokens :=
      [.plainWord (CleanText.mkClean "Why?"),
       .plainWord (CleanText.mkClean "(alpha"),
       .punct (CleanText.mkClean "!"),
       .plainWord (CleanText.mkClean "[BETA"),
       .punct (CleanText.mkClean ":"),
       .plainWord (CleanText.mkClean "WORLD"),
       .plainWord (CleanText.mkClean "next"),
       .punct (CleanText.mkClean "?"),
       .plainWord (CleanText.mkClean "after"),
       .plainWord (CleanText.mkClean "storm!"),
       .plainWord (CleanText.mkClean "end")] }
  assertTrue "WorkTitle.renderSentenceCase ?/!/open delim/colon"
    (wt.renderSentenceCase.val == "Why? (Alpha! [Beta: world next? After storm! End")

def runChecks : IO Unit := do
  checkItx01To03
  checkItx04To07
  checkItx08To12
  checkItx13To18
  checkTitleCapitalization
  IO.println "Tests.HardeningInText: PASS (ITX-01..20 + Title)"

end Tests.HardeningInText
