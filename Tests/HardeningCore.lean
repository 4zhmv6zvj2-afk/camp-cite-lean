import CampCite.Core
import CampCite.Export

namespace Tests.HardeningCore

open CampCite.Core
open CampCite.Export

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"HardeningCore FAIL: {label}"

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

private def checkTitleLongOpenDelims : IO Unit := do
  let n := 16000
  let chars := List.replicate n '(' ++ "alpha".toList
  match CleanText.ofChars? chars with
  | none => throw <| IO.userError "HardeningCore FAIL: CleanText.ofChars? rejected delimiters"
  | some t =>
    let res := Title.capitalizeClean t
    let expected := List.replicate n '(' ++ "Alpha".toList
    assertTrue "Title.capitalizeClean 16000 leading delimiters"
      (res.chars.length == n + 5 && res.chars == expected)

private def checkCitationItemSuppressDateRoundTrip : IO Unit := do
  let itTrue : CitationItem :=
    { recordId := CleanText.mkClean "r1"
      locator := some (.single 8)
      suppressDate := true }
  let encTrue := WireCore.encodeCitationItem itTrue
  match encTrue with
  | .jobj kvs =>
    assertTrue "encodeCitationItem includes suppressDate when true"
      (WireCore.objField? kvs "suppressDate" == some (.jbool true))
  | _ => throw <| IO.userError "HardeningCore FAIL: encodeCitationItem not object"
  match WireCore.decodeCitationItem encTrue with
  | .ok decoded => assertTrue "decodeCitationItem suppressDate=true round-trip" (decoded == itTrue)
  | .error _ => throw <| IO.userError "HardeningCore FAIL: decodeCitationItem failed for suppressDate=true"
  let itFalse : CitationItem := { recordId := CleanText.mkClean "r1" }
  match WireCore.encodeCitationItem itFalse with
  | .jobj kvs =>
    assertTrue "encodeCitationItem omits suppressDate when false"
      ((WireCore.objField? kvs "suppressDate").isNone)
  | _ => throw <| IO.userError "HardeningCore FAIL: encodeCitationItem not object"

def runChecks : IO Unit := do
  checkTitleCapitalization
  checkTitleLongOpenDelims
  checkCitationItemSuppressDateRoundTrip
  IO.println "Tests.HardeningCore: PASS (Title + 16k delims + suppressDate round-trip)"

end Tests.HardeningCore
