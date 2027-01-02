import CampCite.Core
import CampCite.MLA9.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.MLA9
open CampCite.Export.WireCore

private def isAsciiAlnumOrUnderscoreMLA (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

/-- MLA 9th explicitly unsupported codes: §5.131 cross-refs, §5.132 annotated bibliographies, or `unsupported_*`. -/
def isUnsupportedMLACode (cs : List Char) : Bool :=
  cs == "5.131".toList || cs == "5.132".toList ||
  (if listHasPrefix cs "unsupported_".toList then
    let rest := cs.drop 12
    !rest.isEmpty && rest.all isAsciiAlnumOrUnderscoreMLA
  else false)

def decodeMLASection (v : JsonVal) : Except WireError MLASection := do
  let ct ← reqClean "section" v
  match MLASection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedMLACode ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def mlaContainerAllowedKeys : List String :=
  ["title", "titlePreserveCase", "contributors", "version", "number", "volume", "issue",
   "publisher", "date", "location", "locator", "doi", "url", "accessedDate"]

def encodeMLAContainerFields (c : MLAContainer) : List (String × Option JsonVal) :=
  [ ("title", c.title.map (fun t => .jstr t.text.val)),
    ("titlePreserveCase", if c.titlePreserveCase then some (.jbool true) else none),
    ("contributors", if c.contributors.isEmpty then none else some (.jarr (c.contributors.map encodeContributor))),
    ("version", c.version.map (fun t => .jstr t.val)),
    ("number", c.number.map (fun t => .jstr t.val)),
    ("volume", c.volume.map (fun t => .jstr t.val)),
    ("issue", c.issue.map (fun t => .jstr t.val)),
    ("publisher", c.publisher.map (fun t => .jstr t.val)),
    ("date", some (encodeDateStatus c.date)),
    ("location", c.location.map (fun t => .jstr t.val)),
    ("locator", c.locator.map encodeLocator),
    ("doi", c.doi.map (fun u => .jstr u.raw.val)),
    ("url", c.url.map (fun u => .jstr u.raw.val)),
    ("accessedDate", c.accessedDate.map encodePartialDate) ]

def encodeMLAContainer (c : MLAContainer) : JsonVal :=
  .jobj (optFields (encodeMLAContainerFields c))

def decodeMLAContainer (v : JsonVal) : Except WireError MLAContainer := do
  let kvs ← reqObj "secondContainer" v
  checkAllowedKeys mlaContainerAllowedKeys kvs
  let title := (← optCleanField kvs "title").map (fun t => { text := t })
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let contributors ← optContributorsField kvs "contributors"
  let version ← optCleanField kvs "version"
  let number ← optCleanField kvs "number"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let publisher ← optCleanField kvs "publisher"
  let date ← optDateStatusField kvs "date"
  let location ← optCleanField kvs "location"
  let locator ← optLocatorField kvs "locator"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  .ok { title, titlePreserveCase, contributors, version, number, volume, issue,
        publisher, date, location, locator, doi, url, accessedDate }

def optMLAContainerField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option MLAContainer) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some cv => some <$> decodeMLAContainer cv

def optOptBoolFieldMLA (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option Bool) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some (.jbool b) => .ok (some b)
  | some _ => .error (.invalidValue k "expected boolean")

def optOptWorkTitleFieldMLA (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option WorkTitle) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some tv => some <$> decodeWorkTitle tv

def mlaRecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "otherContributors", "hasEtAl",
   "title", "titlePreserveCase", "shortTitle", "isTitleDescription", "isStandalone",
   "containerTitle", "containerPreserveCase", "version", "number", "volume", "issue",
   "publisher", "publisherPlace", "date", "originalDate", "location", "locator",
   "doi", "url", "accessedDate", "genre", "institution", "handle",
   "secondContainer", "inTextOnly", "secondaryOnly"]

def encodeMLARecordFields (r : MLARecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.mlaSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("otherContributors", if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("shortTitle", r.shortTitle.map encodeWorkTitle),
    ("isTitleDescription", if r.isTitleDescription then some (.jbool true) else none),
    ("isStandalone", r.isStandalone.map .jbool),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("containerPreserveCase", if r.containerPreserveCase then some (.jbool true) else none),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("number", r.number.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("publisherPlace", r.publisherPlace.map (fun t => .jstr t.val)),
    ("date", some (encodeDateStatus r.date)),
    ("originalDate", r.originalDate.map encodePartialDate),
    ("location", r.location.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("genre", r.genre.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("handle", r.handle.map (fun t => .jstr t.val)),
    ("secondContainer", r.secondContainer.map encodeMLAContainer),
    ("inTextOnly", if r.inTextOnly then some (.jbool true) else none),
    ("secondaryOnly", if r.secondaryOnly then some (.jbool true) else none) ]

def encodeMLARecord (r : MLARecord) : JsonVal :=
  .jobj (optFields (encodeMLARecordFields r))

def reqMLASectionField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError MLASection :=
  match objField? kvs k with
  | some sv => decodeMLASection sv
  | none => .error (.missingField k)

def decodeMLARecord (v : JsonVal) : Except WireError MLARecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys mlaRecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let mlaSection ← reqMLASectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let otherContributors ← optContributorsField kvs "otherContributors"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let shortTitle ← optOptWorkTitleFieldMLA kvs "shortTitle"
  let isTitleDescription ← optBoolField kvs "isTitleDescription" false
  let isStandalone ← optOptBoolFieldMLA kvs "isStandalone"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let containerPreserveCase ← optBoolField kvs "containerPreserveCase" false
  let version ← optCleanField kvs "version"
  let number ← optCleanField kvs "number"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let date ← optDateStatusField kvs "date"
  let originalDate ← optPartialDateField kvs "originalDate"
  let location ← optCleanField kvs "location"
  let locator ← optLocatorField kvs "locator"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let genre ← optCleanField kvs "genre"
  let institution ← optCleanField kvs "institution"
  let handle ← optCleanField kvs "handle"
  let secondContainer ← optMLAContainerField kvs "secondContainer"
  let inTextOnly ← optBoolField kvs "inTextOnly" false
  let secondaryOnly ← optBoolField kvs "secondaryOnly" false
  .ok { id, mlaSection, creators, editors, translators, otherContributors, hasEtAl,
        title, titlePreserveCase, shortTitle, isTitleDescription, isStandalone,
        containerTitle, containerPreserveCase, version, number, volume, issue,
        publisher, publisherPlace, date, originalDate, location, locator,
        doi, url, accessedDate, genre, institution, handle,
        secondContainer, inTextOnly, secondaryOnly }

def encodeMLADocument (doc : MLADocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr "mla9"),
    ("records", .jarr (doc.records.map encodeMLARecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeMLADocumentVal (v : JsonVal) : Except WireError MLADocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  match objField? kvs "style" with
  | some (.jstr "mla9") => .ok ()
  | some (.jstr s) => .error (.invalidValue "style" s)
  | some _ => .error (.invalidValue "style" "expected string")
  | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeMLARecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters }

def encodeMLADocumentJson (doc : MLADocument) : String :=
  printJson (encodeMLADocument doc)

def decodeMLADocumentJson (b : JsonBounds) (raw : String) :
    Except WireError MLADocument := do
  let jv ← parseJson b raw
  decodeMLADocumentVal jv

def validMLASection : MLASection → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedMLACode sid.chars && (MLASection.parse sid.val).isNone
  | _ => true

def validMLAContainerForWire (c : MLAContainer) : Bool :=
  match c.doi with
  | none => true
  | some u => u.isValidDoi

def optTitleWithinLimitMLA : Option WorkTitle → Bool
  | none => true
  | some wt => workTitleCharCount wt <= maxTitleChars

def validMLARecordForWire (r : MLARecord) : Bool :=
  validMLASection r.mlaSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  optTitleWithinLimitMLA r.shortTitle &&
  (match r.doi with | none => true | some u => u.isValidDoi) &&
  (match r.secondContainer with | none => true | some c => validMLAContainerForWire c)

def withinMLAWireBounds (b : JsonBounds) (doc : MLADocument) : Bool :=
  let jv := encodeMLADocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validMLARecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
