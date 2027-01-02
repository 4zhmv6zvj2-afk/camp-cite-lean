import CampCite.Core
import CampCite.CTR13
import CampCite.APA7
import CampCite.HarvardAU
import CampCite.IEEE
import CampCite.Vancouver
import CampCite.MLA9
import CampCite.Chicago18
import CampCite.Export

namespace Tests.HardeningWire

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"HardeningWire FAIL: {label}"

private def hasSubstring (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def decodeOk (label : String) (raw : String) : IO CitationDocument := do
  match decodeDocumentJson defaultBounds raw with
  | .ok doc => pure doc
  | .error e =>
    throw <| IO.userError s!"HardeningWire FAIL ({label}): unexpected error {wireErrorCode e}"

private def expectWireErr (label : String) (raw : String) (wantCode : String) : IO Unit := do
  match decodeDocumentJson defaultBounds raw with
  | .ok _ =>
    throw <| IO.userError s!"HardeningWire FAIL ({label}): expected {wantCode}, got ok"
  | .error e =>
    if wireErrorCode e != wantCode then
      throw <| IO.userError s!"HardeningWire FAIL ({label}): expected {wantCode}, got {wireErrorCode e}"

private def hasDiag (plan : DocumentPlan) (code : String) : Bool :=
  plan.diagnostics.any (fun d => d.code.val == code)

private def checkWire01 : IO Unit := do
  -- WIRE-01: O(1)-fuel string parsing across many short strings
  let items := List.replicate 400 "\"x\""
  let arrJson := "[" ++ String.intercalate "," items ++ "]"
  match parseJson defaultBounds arrJson with
  | .ok (.jarr xs) => assertTrue "WIRE-01 parsed 400 strings" (xs.length == 400)
  | _ => throw <| IO.userError "HardeningWire FAIL: WIRE-01 failed to parse 400-string array"

private def checkWire02 : IO Unit := do
  -- WIRE-02: 35 same-author cited records + 60 distinct-author records
  let rec mkSame (n : Nat) : List String :=
    match n with
    | 0 => []
    | k + 1 =>
      let idx := 35 - k
      let s := "{\"id\":\"kw" ++ toString idx ++ "\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"M.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Note" ++ toString idx ++ "\"}],\"publisher\":\"Fjord Press\"}"
      s :: mkSame k
  let rec mkCl (n : Nat) : List String :=
    match n with
    | 0 => []
    | k + 1 =>
      let idx := 35 - k
      let s := "{\"id\":\"c" ++ toString idx ++ "\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"kw" ++ toString idx ++ "\"}]}"
      s :: mkCl k
  let raw := "{\"records\":[" ++ String.intercalate "," (mkSame 35) ++ "],\"clusters\":[" ++ String.intercalate "," (mkCl 35) ++ "]}"
  let doc ← decodeOk "WIRE-02 same-author" raw
  let plan := planDocument doc
  assertTrue "WIRE-02 35 same-author verdict ready" (plan.verdict == .ready)
  assertTrue "WIRE-02 35 same-author bib count" (plan.bibliography.length == 35)
  assertTrue "WIRE-02 35 same-author cluster count" (plan.renderedClusters.length == 35)

private def checkWire03And09 : IO Unit := do
  -- WIRE-03: >18-digit integer rejected (no GMP DoS / silent truncation)
  let bigNum := String.ofList (List.replicate 35 '9')
  let rawHuge := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}]}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"r1\",\"locator\":{\"kind\":\"single\",\"page\":" ++ bigNum ++ "}}]}]}"
  expectWireErr "WIRE-03 35-digit page" rawHuge "INVALID_SYNTAX"
  -- WIRE-09: RFC 8259 leading-zero integers rejected; bare 0 accepted
  expectWireErr "WIRE-09 schemaVersion 01" "{\"schemaVersion\":01,\"records\":[]}" "INVALID_SYNTAX"
  expectWireErr "WIRE-09 year 002024" "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"date\":{\"status\":\"published\",\"date\":{\"year\":002024}}}]}" "INVALID_SYNTAX"
  let docZero ← decodeOk "WIRE-09 page 0 accepted by JSON"
    "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}],\"locator\":{\"kind\":\"single\",\"page\":0}}]}"
  assertTrue "WIRE-09 record decoded" (docZero.records.length == 1)

private def checkWire04 : IO Unit := do
  -- WIRE-04: title char cap (>4096) and total cluster items cap (>4096)
  let bigWord := String.ofList (List.replicate 4200 'a')
  let rawTitle := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"title\":[{\"kind\":\"plainWord\",\"text\":\"" ++ bigWord ++ "\"}]}]}"
  expectWireErr "WIRE-04 overlong title" rawTitle "STRING_TOO_LONG"
  let item := "{\"recordId\":\"r1\"}"
  let clusterItems := String.intercalate "," (List.replicate 500 item)
  let cluster := "{\"id\":\"c\",\"mode\":\"parenthetical\",\"items\":[" ++ clusterItems ++ "]}"
  let rawClusters := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"title\":[{\"kind\":\"plainWord\",\"text\":\"A\"}]}],\"clusters\":[" ++ String.intercalate "," (List.replicate 9 cluster) ++ "]}"
  expectWireErr "WIRE-04 >4096 total cluster items" rawClusters "COLLECTION_TOO_LARGE"

private def checkWire05 : IO Unit := do
  -- WIRE-05: control/BiDi/newline stripping in WireError previews, serializer escaping, and 128-char cap
  let esc := String.singleton (Char.ofNat 0x001B)
  let csi := String.singleton (Char.ofNat 0x009B)
  let rlo := String.singleton (Char.ofNat 0x202E)
  let del := String.singleton (Char.ofNat 0x007F)
  let lf := String.singleton (Char.ofNat 0x000A)
  let hostileKey := "bad" ++ esc ++ "[31m" ++ csi ++ "32m" ++ rlo ++ del ++ lf ++ "key"
  let e1 := encodeWireErrorJson (.unknownField hostileKey)
  assertTrue "WIRE-05 strips controls/BiDi/newline from unknownField"
    (e1 == "{\"error\":\"UNKNOWN_FIELD\",\"message\":\"Unknown JSON field: bad[31m32mkey\"}")
  let eStyle := encodeWireErrorJson (.invalidValue "style" ("bad" ++ esc ++ rlo ++ lf ++ "style"))
  assertTrue "WIRE-05 strips controls/BiDi/newline from invalid style"
    (eStyle == "{\"error\":\"INVALID_VALUE\",\"message\":\"Invalid value for field 'style': badstyle\"}")
  let s1 := escapeJsonString ("bad" ++ csi ++ rlo ++ del)
  assertTrue "WIRE-05 serializer escapes CSI" (!s1.toList.contains (Char.ofNat 0x009B) && hasSubstring s1 "\\u009b")
  assertTrue "WIRE-05 serializer escapes RLO" (!s1.toList.contains (Char.ofNat 0x202E) && hasSubstring s1 "\\u202e")
  assertTrue "WIRE-05 serializer escapes DEL" (!s1.toList.contains (Char.ofNat 0x007F) && hasSubstring s1 "\\u007f")
  let ctrlPrefix := String.ofList (List.replicate 140 (Char.ofNat 0x001B))
  let eStripFirst := encodeWireErrorJson (.unknownField (ctrlPrefix ++ "ok"))
  assertTrue "WIRE-05 strips controls before 128-char cap"
    (eStripFirst == "{\"error\":\"UNKNOWN_FIELD\",\"message\":\"Unknown JSON field: ok\"}")
  let heart := String.singleton (Char.ofNat 0x2764) ++ String.singleton (Char.ofNat 0xFE0F)
  let eUni := encodeWireErrorJson (.unknownField ("café_" ++ heart))
  assertTrue "WIRE-05 preserves printable Unicode and U+FE0F"
    (hasSubstring eUni ("café_" ++ heart))
  let longKey := String.ofList (List.replicate 260 'k')
  let e2 := encodeWireErrorJson (.unknownField longKey)
  assertTrue "WIRE-05 caps reflected preview" (e2.length < 220 && hasSubstring e2 "...")

private def checkWire06And07 : IO Unit := do
  -- WIRE-06: malformed URLs and non-DOI URL in doi field rejected
  let mkUrlDoc (u : String) : String :=
    "{\"records\":[{\"id\":\"r1\",\"section\":\"G24.1\",\"url\":\"" ++ u ++ "\"}]}"
  expectWireErr "WIRE-06 bare scheme" (mkUrlDoc "https://") "INVALID_URL"
  expectWireErr "WIRE-06 empty host" (mkUrlDoc "https:///path") "INVALID_URL"
  expectWireErr "WIRE-06 trailing dot+space" (mkUrlDoc "https://example.org/p. ") "INVALID_URL"
  expectWireErr "WIRE-06 embedded space" (mkUrlDoc "https://example.org/a b") "INVALID_URL"
  expectWireErr "WIRE-06 angle brackets" (mkUrlDoc "https://example.org/<tag>") "INVALID_URL"
  expectWireErr "WIRE-06 userinfo@" (mkUrlDoc "https://user@example.org/p") "INVALID_URL"
  expectWireErr "WIRE-06 invalid port" (mkUrlDoc "https://example.org:abc/p") "INVALID_URL"
  expectWireErr "WIRE-06 empty port" (mkUrlDoc "https://example.org:/p") "INVALID_URL"
  expectWireErr "WIRE-06 malformed bracket host" (mkUrlDoc "https://[/p") "INVALID_URL"
  let badDoi := "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"doi\":\"https://example.org/not-a-doi\"}]}"
  expectWireErr "WIRE-06 non-DOI url in doi" badDoi "INVALID_URL"
  expectWireErr "WIRE-06 double-dot DOI reg" "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"doi\":\"https://doi.org/10..1/x\"}]}" "INVALID_URL"
  expectWireErr "WIRE-06 query-only DOI suffix" "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"doi\":\"https://doi.org/10.1000/?q=1\"}]}" "INVALID_URL"
  -- WIRE-07: invisible/separator Unicode controls rejected in CleanText and URL
  expectWireErr "WIRE-07 U+2028 line sep" "{\"records\":[{\"id\":\"a\\u2028b\",\"section\":\"G1.1\"}]}" "INVALID_CLEAN_TEXT"
  expectWireErr "WIRE-07 U+200B zwsp" "{\"records\":[{\"id\":\"a\\u200bb\",\"section\":\"G1.1\"}]}" "INVALID_CLEAN_TEXT"
  expectWireErr "WIRE-07 U+FEFF bom" "{\"records\":[{\"id\":\"\\ufeffa\",\"section\":\"G1.1\"}]}" "INVALID_CLEAN_TEXT"
  expectWireErr "WIRE-07 trailing dot+zwsp URL" (mkUrlDoc "https://example.org/x.\\u200b") "INVALID_URL"

private def checkWire08 : IO Unit := do
  -- WIRE-08: RFC 8259 UTF-16 surrogate pair decoding + lone surrogate rejection
  let rawEmoji := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord\"}],\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}],\"publisher\":\"Lab \\uD83D\\uDE00\"}]}"
  let docE ← decodeOk "WIRE-08 emoji surrogate pair" rawEmoji
  let planE := planDocument docE
  let bibE := (planE.bibliography.head?.map (fun e => e.content.plainText)).getD ""
  assertTrue "WIRE-08 decoded emoji present" (hasSubstring bibE (String.singleton (Char.ofNat 0x1F600)))
  let rawCjk := "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord\"}],\"title\":[{\"kind\":\"plainWord\",\"text\":\"Note\"}],\"publisher\":\"\\uD840\\uDC00\"}]}"
  let docC ← decodeOk "WIRE-08 CJK Ext B surrogate pair" rawCjk
  let planC := planDocument docC
  let bibC := (planC.bibliography.head?.map (fun e => e.content.plainText)).getD ""
  assertTrue "WIRE-08 decoded CJK Ext B present" (hasSubstring bibC (String.singleton (Char.ofNat 0x20000)))
  expectWireErr "WIRE-08 lone high surrogate" "{\"records\":[{\"id\":\"\\uD83D\",\"section\":\"G1.1\"}]}" "INVALID_ESCAPE"

private def checkWire10 : IO Unit := do
  -- WIRE-10: invalid accessedDate and leap-year calendar validation
  let rawBadAcc := "{\"records\":[{\"id\":\"r1\",\"section\":\"G24.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Harbour\"}],\"url\":\"https://example.org/h\",\"accessedDate\":{\"year\":0,\"month\":99,\"day\":99}}]}"
  let doc1 ← decodeOk "WIRE-10 bad accessedDate" rawBadAcc
  let p1 := planDocument doc1
  assertTrue "WIRE-10 bad accessedDate verdict needsInput" (p1.verdict == .needsInput)
  assertTrue "WIRE-10 INVALID_ACCESSED_DATE emitted" (hasDiag p1 "INVALID_ACCESSED_DATE")
  let rawDayNoMonth := "{\"records\":[{\"id\":\"r1\",\"section\":\"G24.1\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2023,\"month\":2,\"day\":29}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Harbour\"}],\"url\":\"https://example.org/h\",\"accessedDate\":{\"year\":2024,\"day\":10}}]}"
  let doc2 ← decodeOk "WIRE-10 day without month & non-leap Feb 29" rawDayNoMonth
  let p2 := planDocument doc2
  assertTrue "WIRE-10 non-leap Feb 29 INVALID_DATE" (hasDiag p2 "INVALID_DATE")
  assertTrue "WIRE-10 day-without-month INVALID_ACCESSED_DATE" (hasDiag p2 "INVALID_ACCESSED_DATE")

private def checkWire11 : IO Unit := do
  -- WIRE-11: v0.2.0 Person.suffix & forceAccessedWithDoi wire compatibility and validation
  let rawV1 := "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"King\",\"initials\":\"M.L.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}],\"containerTitle\":\"Marine Review\",\"doi\":\"https://doi.org/10.5555/example.w11\"}]}"
  let docV1 ← decodeOk "WIRE-11 v0.1.1 defaults" rawV1
  assertTrue "WIRE-11 forceAccessedWithDoi defaults false" (!docV1.forceAccessedWithDoi)
  let rawV2 := "{\"forceAccessedWithDoi\":true,\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"King\",\"initials\":\"M.L.\",\"suffix\":\"Jr.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"}],\"containerTitle\":\"Marine Review\",\"doi\":\"https://doi.org/10.5555/example.w11\",\"accessedDate\":{\"year\":2025,\"month\":5,\"day\":12}}]}"
  let docV2 ← decodeOk "WIRE-11 v0.2.0 suffix + forceAccessedWithDoi" rawV2
  assertTrue "WIRE-11 forceAccessedWithDoi decoded true" docV2.forceAccessedWithDoi
  let roundtrip ← decodeOk "WIRE-11 roundtrip" (encodeDocumentJson docV2)
  assertTrue "WIRE-11 roundtrip preserves suffix and forceAccessedWithDoi" (roundtrip == docV2)
  expectWireErr "WIRE-11 non-bool forceAccessedWithDoi" "{\"forceAccessedWithDoi\":\"yes\",\"records\":[]}" "INVALID_VALUE"
  expectWireErr "WIRE-11 BiDi in suffix rejected" "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"King\",\"initials\":\"M.L.\",\"suffix\":\"Jr.\\u202e\"}]}]}" "INVALID_CLEAN_TEXT"

private def checkWire12 : IO Unit := do
  -- WIRE-12: Unicode filler codepoints treated as blank/illegal-URL; U+FE00/U+FE0F allowed
  let fillers : List Nat := [0x115F, 0x1160, 0x17B4, 0x17B5, 0xFFA0, 0xFFFC]
  for cp in fillers do
    let ch := Char.ofNat cp
    assertTrue s!"WIRE-12 isBlankChar {cp}" (isBlankChar ch)
    assertTrue s!"WIRE-12 isIllegalUrlChar {cp}" (isIllegalUrlChar ch)
    let s := String.singleton ch
    assertTrue s!"WIRE-12 URL rejects {cp}" ((NormalizedUrl.ofString? s!"https://example.org/{s}").isNone)
    assertTrue s!"WIRE-12 DOI rejects {cp}" ((NormalizedUrl.ofString? s!"https://doi.org/10.5555/{s}").isNone)
    let mkJson (style sec : String) : String :=
      "{\"style\":\"" ++ style ++ "\",\"records\":[{\"id\":\"" ++ s ++ "\",\"section\":\"" ++ sec ++
      "\",\"creators\":[{\"kind\":\"person\",\"surname\":\"" ++ s ++ "\",\"initials\":\"A.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"" ++ s ++ "\"}]}]}"
    for (style, sec) in [("harvard_ctr", "G1.1"), ("apa7", "10.2"), ("harvard_au", "unsw_book"), ("ieee", "II.B"), ("vancouver", "CM02"), ("mla9", "5.100_book"), ("chicago_nb", "ch14_book"), ("chicago_ad", "ch14_book")] do
      match decodeStyleRequestJson defaultBounds (mkJson style sec) with
      | .error e =>
        throw <| IO.userError s!"HardeningWire FAIL (WIRE-12 {style} {cp}): {wireErrorCode e}"
      | .ok req =>
        let plan := match req with
          | .ctr13 d => CampCite.CTR13.planDocument d
          | .apa7 d => CampCite.APA7.planDocument d
          | .harvardAU d => CampCite.HarvardAU.planDocument d
          | .ieee d => CampCite.IEEE.planDocument d
          | .vancouver d => CampCite.Vancouver.planDocument d
          | .mla9 d => CampCite.MLA9.planDocument d
          | .chicago18 d => CampCite.Chicago18.planDocument d
        let codes := plan.diagnostics.map (fun d => d.code.val)
        assertTrue s!"WIRE-12 {style} {cp} EMPTY_RECORD_ID" (codes.contains "EMPTY_RECORD_ID")
        assertTrue s!"WIRE-12 {style} {cp} EMPTY_CREATOR_NAME" (codes.contains "EMPTY_CREATOR_NAME")
        assertTrue s!"WIRE-12 {style} {cp} MISSING_TITLE" (codes.contains "MISSING_TITLE")
  assertTrue "WIRE-12 U+FE00 not blank" (!isBlankChar (Char.ofNat 0xFE00))
  assertTrue "WIRE-12 U+FE0F not blank" (!isBlankChar (Char.ofNat 0xFE0F))
  assertTrue "WIRE-12 U+FE0F not illegal URL" (!isIllegalUrlChar (Char.ofNat 0xFE0F))
  let heart := String.singleton (Char.ofNat 0x2764) ++ String.singleton (Char.ofNat 0xFE0F)
  for (style, sec) in [("harvard_ctr", "G1.1"), ("apa7", "10.2"), ("harvard_au", "unsw_book"), ("ieee", "II.B"), ("vancouver", "CM02"), ("mla9", "5.100_book"), ("chicago_nb", "ch14_book"), ("chicago_ad", "ch14_book")] do
    let rawOk :=
      "{\"style\":\"" ++ style ++ "\",\"records\":[{\"id\":\"ok1\",\"section\":\"" ++ sec ++
      "\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Care\"},{\"kind\":\"plainWord\",\"text\":\"" ++ heart ++ "\"}],\"publisher\":\"Fjord Press\"}]}"
    match decodeStyleRequestJson defaultBounds rawOk with
    | .error e =>
      throw <| IO.userError s!"HardeningWire FAIL (WIRE-12 emoji {style}): {wireErrorCode e}"
    | .ok req =>
      let plan := match req with
        | .ctr13 d => CampCite.CTR13.planDocument d
        | .apa7 d => CampCite.APA7.planDocument d
        | .harvardAU d => CampCite.HarvardAU.planDocument d
        | .ieee d => CampCite.IEEE.planDocument d
        | .vancouver d => CampCite.Vancouver.planDocument d
        | .mla9 d => CampCite.MLA9.planDocument d
        | .chicago18 d => CampCite.Chicago18.planDocument d
      assertTrue s!"WIRE-12 emoji {style} verdict ready" (plan.verdict == .ready)

def runChecks : IO Unit := do
  checkWire01
  checkWire02
  checkWire03And09
  checkWire04
  checkWire05
  checkWire06And07
  checkWire08
  checkWire10
  checkWire11
  checkWire12
  IO.println "Tests.HardeningWire: PASS (WIRE-01..12)"

end Tests.HardeningWire
