import CampCite.Core
import CampCite.Export.Json

namespace CampCite.Export

open CampCite.Core

namespace WireCore

def objField? (kvs : List (String × JsonVal)) (k : String) : Option JsonVal :=
  match kvs.find? (fun p => p.1 == k) with
  | some (_, v) => some v
  | none => none

def checkAllowedKeys (allowed : List String) (kvs : List (String × JsonVal)) :
    Except WireError Unit :=
  match kvs.find? (fun p => !allowed.contains p.1) with
  | some (bad, _) => .error (.unknownField bad)
  | none => .ok ()

def reqObj (field : String) : JsonVal → Except WireError (List (String × JsonVal))
  | .jobj kvs => .ok kvs
  | _ => .error (.invalidValue field "expected JSON object")

def reqStr (field : String) : JsonVal → Except WireError String
  | .jstr s => .ok s
  | _ => .error (.invalidValue field "expected JSON string")

def reqClean (field : String) (v : JsonVal) : Except WireError CleanText := do
  let s ← reqStr field v
  match CleanText.ofString? s with
  | some ct => .ok ct
  | none => .error (.invalidCleanText field)

def optCleanField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option CleanText) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some v => some <$> reqClean k v

def reqCleanField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError CleanText :=
  match objField? kvs k with
  | none => .error (.missingField k)
  | some v => reqClean k v

def optNatField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option Nat) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some (.jnat n) => .ok (some n)
  | some _ => .error (.invalidValue k "expected non-negative integer")

def reqNatField (kvs : List (String × JsonVal)) (k : String) : Except WireError Nat :=
  match objField? kvs k with
  | none => .error (.missingField k)
  | some (.jnat n) => .ok n
  | some _ => .error (.invalidValue k "expected non-negative integer")

def optBoolField (kvs : List (String × JsonVal)) (k : String) (defaultVal : Bool) :
    Except WireError Bool :=
  match objField? kvs k with
  | none | some .jnull => .ok defaultVal
  | some (.jbool b) => .ok b
  | some _ => .error (.invalidValue k "expected boolean")

def optUrlField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option NormalizedUrl) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some v => do
    let s ← reqStr k v
    match NormalizedUrl.ofString? s with
    | some u => .ok (some u)
    | none => .error (.invalidUrl k)

def decodeList {α : Type} (field : String) (dec : JsonVal → Except WireError α) :
    JsonVal → Except WireError (List α)
  | .jarr xs => xs.mapM dec
  | _ => .error (.invalidValue field "expected JSON array")

def optFields (xs : List (String × Option JsonVal)) : List (String × JsonVal) :=
  xs.filterMap fun (k, mv) => mv.map (fun v => (k, v))

def encodeTitleToken : TitleToken → JsonVal
  | .plainWord t => .jobj [("kind", .jstr "plainWord"), ("text", .jstr t.val)]
  | .properNoun t => .jobj [("kind", .jstr "properNoun"), ("text", .jstr t.val)]
  | .acronym t => .jobj [("kind", .jstr "acronym"), ("text", .jstr t.val)]
  | .quotedSpan t => .jobj [("kind", .jstr "quotedSpan"), ("text", .jstr t.val)]
  | .punct t => .jobj [("kind", .jstr "punct"), ("text", .jstr t.val)]

def decodeTitleToken (v : JsonVal) : Except WireError TitleToken := do
  let kvs ← reqObj "titleToken" v
  checkAllowedKeys ["kind", "text"] kvs
  let kind ← reqCleanField kvs "kind"
  let txt ← reqCleanField kvs "text"
  match kind.val with
  | "plainWord" => .ok (.plainWord txt)
  | "properNoun" => .ok (.properNoun txt)
  | "acronym" => .ok (.acronym txt)
  | "quotedSpan" => .ok (.quotedSpan txt)
  | "punct" => .ok (.punct txt)
  | _ => .error (.invalidValue "titleToken.kind" kind.val)

def maxTitleChars : Nat := 4096

def titleTokenCharCount : TitleToken → Nat
  | .plainWord t | .properNoun t | .acronym t | .quotedSpan t | .punct t => t.chars.length

def workTitleCharCount (wt : WorkTitle) : Nat :=
  wt.tokens.foldl (fun acc tok => acc + titleTokenCharCount tok) 0

def encodeWorkTitle (wt : WorkTitle) : JsonVal :=
  .jarr (wt.tokens.map encodeTitleToken)

def decodeWorkTitle (v : JsonVal) : Except WireError WorkTitle := do
  let toks ← decodeList "title" decodeTitleToken v
  let wt : WorkTitle := { tokens := toks }
  if workTitleCharCount wt > maxTitleChars then
    .error .stringTooLong
  else
    .ok wt

def encodeRole : ContributorRole → JsonVal
  | .author => .jstr "author"
  | .editor => .jstr "editor"
  | .translator => .jstr "translator"
  | .compiler => .jstr "compiler"
  | .illustrator => .jstr "illustrator"
  | .narrator => .jstr "narrator"
  | .custom lbl => .jobj [("custom", .jstr lbl.val)]

def decodeRole (v : JsonVal) : Except WireError ContributorRole :=
  match v with
  | .jstr "author" => .ok .author
  | .jstr "editor" => .ok .editor
  | .jstr "translator" => .ok .translator
  | .jstr "compiler" => .ok .compiler
  | .jstr "illustrator" => .ok .illustrator
  | .jstr "narrator" => .ok .narrator
  | .jobj kvs => do
    checkAllowedKeys ["custom"] kvs
    let lbl ← reqCleanField kvs "custom"
    .ok (.custom lbl)
  | _ => .error (.invalidValue "role" "unknown contributor role")

def encodePersonFields (p : Person) : List (String × Option JsonVal) :=
  [ ("kind", some (.jstr "person")),
    ("surname", some (.jstr p.surname.val)),
    ("initials", some (.jstr p.initials.val)),
    ("particle", p.particle.map (fun t => .jstr t.val)),
    ("suffix", p.suffix.map (fun t => .jstr t.val)),
    ("role", some (encodeRole p.role)),
    ("isStaticOrder", if p.isStaticOrder then some (.jbool true) else none),
    ("isMononym", if p.isMononym then some (.jbool true) else none) ]

def encodeOrgFields (o : Organisation) : List (String × Option JsonVal) :=
  [ ("kind", some (.jstr "organisation")),
    ("name", some (.jstr o.name.val)),
    ("shortName", o.shortName.map (fun t => .jstr t.val)),
    ("parentName", o.parentName.map (fun t => .jstr t.val)) ]

def encodeContributor : Contributor → JsonVal
  | .person p => .jobj (optFields (encodePersonFields p))
  | .organisation o => .jobj (optFields (encodeOrgFields o))

def decodeContributor (v : JsonVal) : Except WireError Contributor := do
  let kvs ← reqObj "contributor" v
  let kind ← reqCleanField kvs "kind"
  match kind.val with
  | "person" =>
    checkAllowedKeys ["kind", "surname", "initials", "particle", "suffix", "role", "isStaticOrder", "isMononym"] kvs
    let surname ← reqCleanField kvs "surname"
    let initials ← reqCleanField kvs "initials"
    let particle ← optCleanField kvs "particle"
    let suffix ← optCleanField kvs "suffix"
    let role ← match objField? kvs "role" with
      | none | some .jnull => .ok ContributorRole.author
      | some rv => decodeRole rv
    let isStaticOrder ← optBoolField kvs "isStaticOrder" false
    let isMononym ← optBoolField kvs "isMononym" false
    .ok (.person { surname, initials, particle, suffix, role, isStaticOrder, isMononym })
  | "organisation" =>
    checkAllowedKeys ["kind", "name", "shortName", "parentName"] kvs
    let name ← reqCleanField kvs "name"
    let shortName ← optCleanField kvs "shortName"
    let parentName ← optCleanField kvs "parentName"
    .ok (.organisation { name, shortName, parentName })
  | _ => .error (.invalidValue "contributor.kind" kind.val)

def encodePartialDateFields (d : PartialDate) : List (String × Option JsonVal) :=
  [ ("year", some (.jnat d.year)),
    ("month", d.month.map .jnat),
    ("day", d.day.map .jnat),
    ("endYear", d.endYear.map .jnat),
    ("endMonth", d.endMonth.map .jnat),
    ("endDay", d.endDay.map .jnat),
    ("season", d.season.map (fun t => .jstr t.val)),
    ("circa", if d.circa then some (.jbool true) else none) ]

def encodePartialDate (d : PartialDate) : JsonVal :=
  .jobj (optFields (encodePartialDateFields d))

def decodePartialDate (v : JsonVal) : Except WireError PartialDate := do
  let kvs ← reqObj "date" v
  checkAllowedKeys ["year", "month", "day", "endYear", "endMonth", "endDay", "season", "circa"] kvs
  let year ← reqNatField kvs "year"
  let month ← optNatField kvs "month"
  let day ← optNatField kvs "day"
  let endYear ← optNatField kvs "endYear"
  let endMonth ← optNatField kvs "endMonth"
  let endDay ← optNatField kvs "endDay"
  let season ← optCleanField kvs "season"
  let circa ← optBoolField kvs "circa" false
  .ok { year, month, day, endYear, endMonth, endDay, season, circa }

def encodeDateStatus : DateStatus → JsonVal
  | .published d => .jobj [("status", .jstr "published"), ("date", encodePartialDate d)]
  | .inPress => .jobj [("status", .jstr "in_press")]
  | .forthcoming => .jobj [("status", .jstr "forthcoming")]
  | .advanceOnline d => .jobj [("status", .jstr "advance_online"), ("date", encodePartialDate d)]
  | .noDate => .jobj [("status", .jstr "no_date")]

def decodeDateStatus (v : JsonVal) : Except WireError DateStatus := do
  let kvs ← reqObj "dateStatus" v
  let st ← reqCleanField kvs "status"
  match st.val with
  | "published" =>
    checkAllowedKeys ["status", "date"] kvs
    match objField? kvs "date" with
    | some dv => .published <$> decodePartialDate dv
    | none => .error (.missingField "date")
  | "advance_online" =>
    checkAllowedKeys ["status", "date"] kvs
    match objField? kvs "date" with
    | some dv => .advanceOnline <$> decodePartialDate dv
    | none => .error (.missingField "date")
  | "in_press" => checkAllowedKeys ["status"] kvs *> .ok .inPress
  | "forthcoming" => checkAllowedKeys ["status"] kvs *> .ok .forthcoming
  | "no_date" => checkAllowedKeys ["status"] kvs *> .ok .noDate
  | _ => .error (.invalidValue "dateStatus.status" st.val)

def encodeLocator : Locator → JsonVal
  | .single p => .jobj [("kind", .jstr "single"), ("page", .jnat p)]
  | .numericRange s f => .jobj [("kind", .jstr "numericRange"), ("start", .jnat s), ("finish", .jnat f)]
  | .alphaRange s f => .jobj [("kind", .jstr "alphaRange"), ("start", .jstr s.val), ("finish", .jstr f.val)]
  | .roman v => .jobj [("kind", .jstr "roman"), ("value", .jstr v.val)]
  | .list ps => .jobj [("kind", .jstr "list"), ("pages", .jarr (ps.map (fun t => .jstr t.val)))]
  | .articleNumber n => .jobj [("kind", .jstr "articleNumber"), ("number", .jstr n.val)]
  | .para s f =>
    .jobj (optFields [("kind", some (.jstr "para")), ("start", some (.jnat s)), ("finish", f.map .jnat)])
  | .statute pin => .jobj [("kind", .jstr "statute"), ("pinpoint", .jstr pin.val)]
  | .timestamp ts => .jobj [("kind", .jstr "timestamp"), ("value", .jstr ts.val)]
  | .actSceneLine act scene line =>
    .jobj [("kind", .jstr "actSceneLine"), ("act", .jstr act.val), ("scene", .jstr scene.val), ("line", .jstr line.val)]
  | .custom text => .jobj [("kind", .jstr "custom"), ("text", .jstr text.val)]

def decodeLocator (v : JsonVal) : Except WireError Locator := do
  let kvs ← reqObj "locator" v
  let kind ← reqCleanField kvs "kind"
  match kind.val with
  | "single" =>
    checkAllowedKeys ["kind", "page"] kvs
    .single <$> reqNatField kvs "page"
  | "numericRange" =>
    checkAllowedKeys ["kind", "start", "finish"] kvs
    .numericRange <$> reqNatField kvs "start" <*> reqNatField kvs "finish"
  | "alphaRange" =>
    checkAllowedKeys ["kind", "start", "finish"] kvs
    .alphaRange <$> reqCleanField kvs "start" <*> reqCleanField kvs "finish"
  | "roman" =>
    checkAllowedKeys ["kind", "value"] kvs
    .roman <$> reqCleanField kvs "value"
  | "list" =>
    checkAllowedKeys ["kind", "pages"] kvs
    match objField? kvs "pages" with
    | some pv => .list <$> decodeList "pages" (reqClean "pages") pv
    | none => .error (.missingField "pages")
  | "articleNumber" =>
    checkAllowedKeys ["kind", "number"] kvs
    .articleNumber <$> reqCleanField kvs "number"
  | "para" =>
    checkAllowedKeys ["kind", "start", "finish"] kvs
    .para <$> reqNatField kvs "start" <*> optNatField kvs "finish"
  | "statute" =>
    checkAllowedKeys ["kind", "pinpoint"] kvs
    .statute <$> reqCleanField kvs "pinpoint"
  | "timestamp" =>
    checkAllowedKeys ["kind", "value"] kvs
    .timestamp <$> reqCleanField kvs "value"
  | "actSceneLine" =>
    checkAllowedKeys ["kind", "act", "scene", "line"] kvs
    .actSceneLine <$> reqCleanField kvs "act" <*> reqCleanField kvs "scene" <*> reqCleanField kvs "line"
  | "custom" =>
    checkAllowedKeys ["kind", "text"] kvs
    .custom <$> reqCleanField kvs "text"
  | _ => .error (.invalidValue "locator.kind" kind.val)

def optLocatorField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option Locator) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some lv => some <$> decodeLocator lv

def encodeCitationItemFields (item : CitationItem) : List (String × Option JsonVal) :=
  [ ("recordId", some (.jstr item.recordId.val)),
    ("prefixText", item.prefixText.map (fun t => .jstr t.val)),
    ("suffixText", item.suffixText.map (fun t => .jstr t.val)),
    ("locator", item.locator.map encodeLocator),
    ("primaryLocator", item.primaryLocator.map encodeLocator),
    ("suppressAuthor", if item.suppressAuthor then some (.jbool true) else none),
    ("suppressDate", if item.suppressDate then some (.jbool true) else none),
    ("secondaryOf", item.secondaryOf.map (fun t => .jstr t.val)) ]

def encodeCitationItem (item : CitationItem) : JsonVal :=
  .jobj (optFields (encodeCitationItemFields item))

def decodeCitationItem (v : JsonVal) : Except WireError CitationItem := do
  let kvs ← reqObj "citationItem" v
  checkAllowedKeys ["recordId", "prefixText", "suffixText", "locator", "primaryLocator", "suppressAuthor", "suppressDate", "secondaryOf"] kvs
  let recordId ← reqCleanField kvs "recordId"
  let prefixText ← optCleanField kvs "prefixText"
  let suffixText ← optCleanField kvs "suffixText"
  let locator ← optLocatorField kvs "locator"
  let primaryLocator ← optLocatorField kvs "primaryLocator"
  let suppressAuthor ← optBoolField kvs "suppressAuthor" false
  let suppressDate ← optBoolField kvs "suppressDate" false
  let secondaryOf ← optCleanField kvs "secondaryOf"
  .ok { recordId, prefixText, suffixText, locator, primaryLocator, suppressAuthor, suppressDate, secondaryOf }

def encodeClusterMode : ClusterMode → JsonVal
  | .parenthetical => .jstr "parenthetical"
  | .narrative => .jstr "narrative"
  | .quote => .jstr "quote"

def decodeClusterMode (v : JsonVal) : Except WireError ClusterMode :=
  match v with
  | .jstr "parenthetical" => .ok .parenthetical
  | .jstr "narrative" => .ok .narrative
  | .jstr "quote" => .ok .quote
  | _ => .error (.invalidValue "cluster.mode" "expected parenthetical|narrative|quote")

def encodeCluster (c : CitationCluster) : JsonVal :=
  .jobj [
    ("id", .jstr c.id.val),
    ("mode", encodeClusterMode c.mode),
    ("items", .jarr (c.items.map encodeCitationItem))
  ]

def decodeCluster (v : JsonVal) : Except WireError CitationCluster := do
  let kvs ← reqObj "cluster" v
  checkAllowedKeys ["id", "mode", "items"] kvs
  let id ← reqCleanField kvs "id"
  let mode ← match objField? kvs "mode" with
    | some mv => decodeClusterMode mv
    | none => .error (.missingField "mode")
  let items ← match objField? kvs "items" with
    | some iv => decodeList "items" decodeCitationItem iv
    | none => .error (.missingField "items")
  .ok { id, mode, items }

def encodeTextStyle : TextStyle → JsonVal
  | .plain => .jstr "plain"
  | .italic => .jstr "italic"
  | .bold => .jstr "bold"
  | .superscript => .jstr "superscript"
  | .smallCaps => .jstr "small_caps"

def encodeTextRun (r : TextRun) : JsonVal :=
  .jobj [("style", encodeTextStyle r.style), ("text", .jstr r.text.val)]

def encodeStyledText (st : StyledText) : JsonVal :=
  .jarr (st.map encodeTextRun)

def encodeSeverity : Severity → JsonVal
  | .error => .jstr "error"
  | .warning => .jstr "warning"
  | .info => .jstr "info"

def encodeDiagnostic (d : Diagnostic) : JsonVal :=
  .jobj (optFields [
    ("code", some (.jstr d.code.val)),
    ("severity", some (encodeSeverity d.severity)),
    ("recordId", d.recordId.map (fun t => .jstr t.val)),
    ("message", some (.jstr d.message.val))
  ])

def encodeVerdict : Verdict → JsonVal
  | .ready => .jstr "ready"
  | .needsInput => .jstr "needs_input"
  | .refused => .jstr "refused"

def encodePlan (p : DocumentPlan) : JsonVal :=
  .jobj [
    ("verdict", encodeVerdict p.verdict),
    ("renderedClusters", .jarr (p.renderedClusters.map fun c =>
      .jobj [("id", .jstr c.id.val), ("runs", encodeStyledText c.content), ("plain", .jstr c.content.plainText)])),
    ("bibliography", .jarr (p.bibliography.map fun e =>
      .jobj [("recordId", .jstr e.recordId.val), ("runs", encodeStyledText e.content), ("plain", .jstr e.content.plainText)])),
    ("diagnostics", .jarr (p.diagnostics.map encodeDiagnostic))
  ]

def optContributorsField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (List Contributor) :=
  match objField? kvs k with
  | none | some .jnull => .ok []
  | some cv => decodeList k decodeContributor cv

def optDateStatusField (kvs : List (String × JsonVal)) (k : String) : Except WireError DateStatus :=
  match objField? kvs k with
  | none | some .jnull => .ok DateStatus.noDate
  | some dv => decodeDateStatus dv

def optWorkTitleField (kvs : List (String × JsonVal)) (k : String) : Except WireError WorkTitle :=
  match objField? kvs k with
  | none | some .jnull => .ok { tokens := [] }
  | some tv => decodeWorkTitle tv

def optPartialDateField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option PartialDate) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some av => some <$> decodePartialDate av

def optDoiField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option NormalizedUrl) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some v => do
    let s ← reqStr k v
    match NormalizedUrl.ofString? s with
    | some u =>
      if u.isValidDoi then .ok (some u)
      else .error (.invalidUrl k)
    | none => .error (.invalidUrl k)

def maxTotalClusterItems : Nat := 4096

def totalClusterItems (clusters : List CitationCluster) : Nat :=
  clusters.foldl (fun acc c => acc + c.items.length) 0

end WireCore

end CampCite.Export
