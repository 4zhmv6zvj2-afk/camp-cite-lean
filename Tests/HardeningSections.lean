import CampCite.Core
import CampCite.CTR13
import CampCite.Export

namespace Tests.HardeningSections

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"HardeningSections FAIL: {label}"

private def hasSubstring (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def planFromJson (label : String) (raw : String) : IO DocumentPlan := do
  match decodeDocumentJson defaultBounds raw with
  | .ok doc => pure (planDocument doc)
  | .error e =>
    throw <| IO.userError s!"HardeningSections FAIL ({label}): decode error {wireErrorCode e}"

private def requireBibPlain (label : String) (plan : DocumentPlan) (rid : String) : IO String := do
  match plan.bibliography.find? (fun e => e.recordId.val == rid) with
  | some e =>
    let txt := e.content.plainText
    if txt.isEmpty then
      throw <| IO.userError s!"HardeningSections FAIL ({label}): empty bibliography text for {rid}"
    pure txt
  | none =>
    throw <| IO.userError s!"HardeningSections FAIL ({label}): missing bibliography entry {rid}"

private def clPlain (plan : DocumentPlan) (cid : String) : String :=
  match plan.renderedClusters.find? (fun c => c.id.val == cid) with
  | some c => c.content.plainText
  | none => ""

private def hasDiag (plan : DocumentPlan) (code : String) : Bool :=
  plan.diagnostics.any (fun d => d.code.val == code)

private def checkSec01 : IO Unit := do
  -- SEC-01: unsupported section suppresses both clusters and bibliography
  let raw := "{\"records\":[{\"id\":\"u1\",\"section\":\"G99.1\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Coin\"}]},{\"id\":\"ok1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"M.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Harbour\"}],\"publisher\":\"Fjord Press\"}],\"clusters\":[{\"id\":\"c1\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"ok1\"}]},{\"id\":\"c2\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"u1\"}]}]}"
  let p ← planFromJson "SEC-01" raw
  assertTrue "SEC-01 refused verdict" (p.verdict == .refused)
  assertTrue "SEC-01 empty renderedClusters" p.renderedClusters.isEmpty
  assertTrue "SEC-01 empty bibliography" p.bibliography.isEmpty
  assertTrue "SEC-01 UNSUPPORTED_SECTION diag" (hasDiag p "UNSUPPORTED_SECTION")

private def checkSec02And03 : IO Unit := do
  -- SEC-02: G1.6 without publisher preserves chapter locator
  let raw2 := "{\"records\":[{\"id\":\"ch1\",\"section\":\"G1.6\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"M.\"}],\"editors\":[{\"kind\":\"person\",\"surname\":\"Lindqvist\",\"initials\":\"S.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Breakwaters\"}],\"containerTitle\":\"Fjord Structures\",\"locator\":{\"kind\":\"numericRange\",\"start\":31,\"finish\":49}}]}"
  let p2 ← planFromJson "SEC-02" raw2
  let b2 ← requireBibPlain "SEC-02" p2 "ch1"
  assertTrue "SEC-02 preserves locator without publisher" (hasSubstring b2 "pp. 31–49.")
  -- SEC-03: G1.6 with dotted edition emits single period
  let raw3 := "{\"records\":[{\"id\":\"ch2\",\"section\":\"G1.6\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Kowalski\",\"initials\":\"M.\"}],\"editors\":[{\"kind\":\"person\",\"surname\":\"Lindqvist\",\"initials\":\"S.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Breakwaters\"}],\"containerTitle\":\"Fjord Structures\",\"edition\":\"3rd edn.\",\"publisher\":\"Fjord Press\",\"locator\":{\"kind\":\"numericRange\",\"start\":12,\"finish\":24}}]}"
  let p3 ← planFromJson "SEC-03" raw3
  let b3 ← requireBibPlain "SEC-03" p3 "ch2"
  assertTrue "SEC-03 no double dot on edition" (!hasSubstring b3 ".." && hasSubstring b3 "3rd edn. Fjord Press, pp. 12–24.")

private def checkSec04And05 : IO Unit := do
  -- SEC-04: empty/whitespace formatTag + medium falls back to default tag (no [])
  let raw4 := "{\"records\":[{\"id\":\"dvd1\",\"section\":\"G22.1c\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Fjord\"},{\"kind\":\"plainWord\",\"text\":\"drift\"}],\"formatTag\":\"   \",\"medium\":\"\",\"publisher\":\"Baltic Media\"},{\"id\":\"sw1\",\"section\":\"G23.2\",\"creators\":[{\"kind\":\"organisation\",\"name\":\"Fjord Labs\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"},{\"kind\":\"plainWord\",\"text\":\"solver\"}],\"formatTag\":\"\",\"medium\":\"  \"}]}"
  let p4 ← planFromJson "SEC-04" raw4
  let bDvd ← requireBibPlain "SEC-04" p4 "dvd1"
  let bSw ← requireBibPlain "SEC-04" p4 "sw1"
  assertTrue "SEC-04 G22.1c fallback [DVD]" (!hasSubstring bDvd "[]" && hasSubstring bDvd "[DVD]")
  assertTrue "SEC-04 G23.2 fallback [Computer program]" (!hasSubstring bSw "[]" && hasSubstring bSw "[Computer program]")
  -- SEC-05: creatorless G7.8 and G24.7 render quoted (not italic) in-text
  let raw5 := "{\"records\":[{\"id\":\"cr1\",\"section\":\"G7.8\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Estuary\"},{\"kind\":\"plainWord\",\"text\":\"notes\"}],\"containerTitle\":\"Course Pack\"},{\"id\":\"wk1\",\"section\":\"G24.7\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Tide\"},{\"kind\":\"plainWord\",\"text\":\"tables\"}],\"containerTitle\":\"Marine Wiki\",\"url\":\"https://example.org/wiki\",\"accessedDate\":{\"year\":2025,\"month\":4,\"day\":2}}],\"clusters\":[{\"id\":\"c78\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"cr1\"}]},{\"id\":\"c247\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"wk1\"}]}]}"
  let p5 ← planFromJson "SEC-05" raw5
  assertTrue "SEC-05 G7.8 quoted in-text" (clPlain p5 "c78" == "('Estuary notes', 2024)")
  assertTrue "SEC-05 G24.7 quoted in-text" (clPlain p5 "c247" == "('Tide tables', 2024)")
  let noItalic := p5.renderedClusters.all (fun cl => cl.content.all (fun r => r.style == .plain))
  assertTrue "SEC-05 part-work clusters have no italic runs" (p5.renderedClusters.length == 2 && noItalic)

private def checkSec06 : IO Unit := do
  -- SEC-06: G7.3/G7.4 without container, G22.3e creatorless, G1.10 editedBy
  let raw6 := "{\"records\":[{\"id\":\"h73\",\"section\":\"G7.3\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Wave\"},{\"kind\":\"plainWord\",\"text\":\"notes\"}]},{\"id\":\"h74\",\"section\":\"G7.4\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Lab\"},{\"kind\":\"plainWord\",\"text\":\"sheet\"}]},{\"id\":\"v22\",\"section\":\"G22.3e\",\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Extra\"},{\"kind\":\"plainWord\",\"text\":\"reel\"}],\"containerTitle\":\"Deep Water\",\"publisher\":\"Baltic Films\"},{\"id\":\"b10\",\"section\":\"G1.10\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"editors\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\",\"role\":\"editor\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Old\"},{\"kind\":\"plainWord\",\"text\":\"charts\"}],\"translator\":\"H. Vargas\",\"publisher\":\"Fjord Press\"}]}"
  let p6 ← planFromJson "SEC-06" raw6
  let b73 ← requireBibPlain "SEC-06" p6 "h73"
  let b74 ← requireBibPlain "SEC-06" p6 "h74"
  let b22 ← requireBibPlain "SEC-06" p6 "v22"
  let b10 ← requireBibPlain "SEC-06" p6 "b10"
  assertTrue "SEC-06 G7.3 no dangling comma/double space"
    (hasSubstring b73 "'Wave notes'. Unpublished." && !hasSubstring b73 "', " && !hasSubstring b73 "  ")
  assertTrue "SEC-06 G7.4 no trailing comma+space" (!b74.endsWith ", " && b74.endsWith "'Lab sheet'.")
  assertTrue "SEC-06 G22.3e no leading space" (b22 == "'Extra reel' (2024). Deep Water. Baltic Films.")
  assertTrue "SEC-06 G1.10 no redundant (ed.)" (!hasSubstring b10 "(ed.)" && hasSubstring b10 "Edited by K. Sato.")

private def checkSec07 : IO Unit := do
  -- SEC-07: blank/NBSP container on G2.1, empty venue on G1.15, empty volume on G1.5, empty id on G25.1
  let raw7a := "{\"records\":[{\"id\":\"j1\",\"section\":\"G2.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Currents\"}],\"containerTitle\":\"\\u00a0 \",\"volume\":\"8\",\"issue\":\"2\"}]}"
  let p7a ← planFromJson "SEC-07a" raw7a
  let b7a ← requireBibPlain "SEC-07a" p7a "j1"
  assertTrue "SEC-07a NBSP container needs_input" (p7a.verdict == .needsInput && hasDiag p7a "MISSING_JOURNAL_TITLE")
  assertTrue "SEC-07a no double comma" (b7a == "Okafor, T. (2024) 'Currents', 8(2)." && !hasSubstring b7a ", ,")
  let raw7bcd := "{\"records\":[{\"id\":\"ex1\",\"section\":\"G1.15\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Fjord\"},{\"kind\":\"plainWord\",\"text\":\"prints\"}],\"venue\":\"\",\"eventDate\":\"June 2024\",\"publisher\":\"Harbour Gallery\"},{\"id\":\"mv1\",\"section\":\"G1.5\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Baltic\"},{\"kind\":\"plainWord\",\"text\":\"chronicle\"}],\"volume\":\"\",\"publisher\":\"Fjord Press\"},{\"id\":\"ml1\",\"section\":\"G25.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Okafor\",\"initials\":\"T.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024,\"month\":5,\"day\":10}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Archive\"},{\"kind\":\"plainWord\",\"text\":\"query\"}],\"containerTitle\":\"Baltic List\",\"identifier\":\"\",\"url\":\"https://example.org/list/9\",\"accessedDate\":{\"year\":2025,\"month\":6,\"day\":1}}]}"
  let p7bcd ← planFromJson "SEC-07bcd" raw7bcd
  let bEx ← requireBibPlain "SEC-07b" p7bcd "ex1"
  let bMv ← requireBibPlain "SEC-07c" p7bcd "mv1"
  let bMl ← requireBibPlain "SEC-07d" p7bcd "ml1"
  assertTrue "SEC-07b G1.15 no dangling . ," (hasSubstring bEx "Fjord prints. June 2024" && !hasSubstring bEx ". ,")
  assertTrue "SEC-07c G1.5 title period preserved" (hasSubstring bMv "Baltic chronicle. Fjord Press.")
  assertTrue "SEC-07d G25.1 URL preserved" (hasSubstring bMl "https://example.org/list/9")

private def checkSec08To11 : IO Unit := do
  -- SEC-08 & SEC-09: terminal ? / . / : deduplication
  let raw89 := "{\"records\":[{\"id\":\"ab1\",\"section\":\"G1.4\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Why\"},{\"kind\":\"plainWord\",\"text\":\"waves\"},{\"kind\":\"punct\",\"text\":\"?\"}],\"narrator\":\"L. Moreau\",\"publisher\":\"Fjord Press\"},{\"id\":\"jdot\",\"section\":\"G2.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Drift\"}],\"containerTitle\":\"Baltic Rev.\"},{\"id\":\"rev1\",\"section\":\"G5.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Why\"},{\"kind\":\"plainWord\",\"text\":\"waves\"},{\"kind\":\"punct\",\"text\":\"?\"}],\"containerTitle\":\"Baltic Review\"},{\"id\":\"col1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Harbour\"},{\"kind\":\"plainWord\",\"text\":\"atlas\"},{\"kind\":\"punct\",\"text\":\":\"}],\"publisher\":\"Fjord Press\"}]}"
  let p89 ← planFromJson "SEC-08/09" raw89
  let bAb1 ← requireBibPlain "SEC-08a" p89 "ab1"
  let bJdot ← requireBibPlain "SEC-08b" p89 "jdot"
  let bRev1 ← requireBibPlain "SEC-08c" p89 "rev1"
  let bCol1 ← requireBibPlain "SEC-09" p89 "col1"
  assertTrue "SEC-08a G1.4 no ?." (hasSubstring bAb1 "Why waves? Narrated by L. Moreau" && !hasSubstring bAb1 "?.")
  assertTrue "SEC-08b G2.1 no .." (hasSubstring bJdot "'Drift', Baltic Rev." && !hasSubstring bJdot "..")
  assertTrue "SEC-08c G5.1 no ?." (hasSubstring bRev1 "'Why waves?'. Baltic Review." && !hasSubstring bRev1 "?.")
  assertTrue "SEC-09 G1.1 no :." (!hasSubstring bCol1 ":." && hasSubstring bCol1 "Harbour atlas. Fjord Press.")
  -- SEC-10 & SEC-11: whitespace normalization, blank/punct-only titles, blank/NBSP surname
  let raw10a := "{\"records\":[{\"id\":\"ws1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"  coastal  \"},{\"kind\":\"plainWord\",\"text\":\"  design  \"}],\"publisher\":\"   \"}]}"
  let p10a ← planFromJson "SEC-10a" raw10a
  let bWs1 ← requireBibPlain "SEC-10a" p10a "ws1"
  assertTrue "SEC-10a trims/collapses & capitalizes" (bWs1 == "Sato, K. (2024) Coastal design.")
  let raw10b := "{\"records\":[{\"id\":\"ws2\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"   \"}],\"publisher\":\"Fjord Press\"},{\"id\":\"pt1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"Sato\",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"punct\",\"text\":\"...\"}],\"publisher\":\"Fjord Press\"},{\"id\":\"bs1\",\"section\":\"G1.1\",\"creators\":[{\"kind\":\"person\",\"surname\":\"\\u00a0 \",\"initials\":\"K.\"}],\"date\":{\"status\":\"published\",\"date\":{\"year\":2024}},\"title\":[{\"kind\":\"plainWord\",\"text\":\"Tides\"}],\"publisher\":\"Fjord Press\"}],\"clusters\":[{\"id\":\"cbs\",\"mode\":\"parenthetical\",\"items\":[{\"recordId\":\"bs1\"}]}]}"
  let p10b ← planFromJson "SEC-10b/11" raw10b
  let bBs1 ← requireBibPlain "SEC-11b" p10b "bs1"
  assertTrue "SEC-10b/11 verdict needs_input" (p10b.verdict == .needsInput)
  assertTrue "SEC-10b/11 MISSING_TITLE & EMPTY_CREATOR_NAME" (hasDiag p10b "MISSING_TITLE" && hasDiag p10b "EMPTY_CREATOR_NAME")
  assertTrue "SEC-11b NBSP surname bib no leading comma" (bBs1 == "Tides (2024) Fjord Press." && !hasSubstring bBs1 ", K.")
  assertTrue "SEC-11b NBSP surname cluster clean" (clPlain p10b "cbs" == "(2024)")

def runChecks : IO Unit := do
  checkSec01
  checkSec02And03
  checkSec04And05
  checkSec06
  checkSec07
  checkSec08To11
  IO.println "Tests.HardeningSections: PASS (SEC-01..11)"

end Tests.HardeningSections
