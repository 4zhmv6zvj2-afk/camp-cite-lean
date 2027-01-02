import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.Chicago18
open CampCite.Export.WireCore

private def isAsciiAlnumOrUnderscoreChicago18 (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

def isUnsupportedChicago18Code (cs : List Char) : Bool :=
  if listHasPrefix cs "unsupported_".toList then
    let rest := cs.drop 12
    !rest.isEmpty && rest.all isAsciiAlnumOrUnderscoreChicago18
  else
    false

def decodeChicago18Section (v : JsonVal) : Except WireError Chicago18Section := do
  let ct ← reqClean "section" v
  match Chicago18Section.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedChicago18Code ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def chicago18RecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "hasEtAl",
   "date", "originalDate", "accessedDate", "title", "titlePreserveCase", "shortTitle",
   "containerTitle", "reviewedWorkTitle", "reviewedAuthor", "edition", "series",
   "volume", "totalVolumes", "issue", "chapterNumber", "locator", "publisher",
   "publisherPlace", "institution", "conferenceName", "conferenceLocation",
   "conferenceDate", "reportNumber", "version", "genre", "medium", "handle",
   "platform", "legalCitation", "court", "jurisdiction", "originalSource",
   "note", "doi", "url"]

def encodeChicago18RecordFields (r : Chicago18Record) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.chicagoSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("date", some (encodeDateStatus r.date)),
    ("originalDate", r.originalDate.map encodePartialDate),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("shortTitle", r.shortTitle.map encodeWorkTitle),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("reviewedWorkTitle", r.reviewedWorkTitle.map encodeWorkTitle),
    ("reviewedAuthor", if r.reviewedAuthor.isEmpty then none else some (.jarr (r.reviewedAuthor.map encodeContributor))),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("series", r.series.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("totalVolumes", r.totalVolumes.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("chapterNumber", r.chapterNumber.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("publisherPlace", r.publisherPlace.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("conferenceName", r.conferenceName.map (fun t => .jstr t.val)),
    ("conferenceLocation", r.conferenceLocation.map (fun t => .jstr t.val)),
    ("conferenceDate", r.conferenceDate.map encodePartialDate),
    ("reportNumber", r.reportNumber.map (fun t => .jstr t.val)),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("genre", r.genre.map (fun t => .jstr t.val)),
    ("medium", r.medium.map (fun t => .jstr t.val)),
    ("handle", r.handle.map (fun t => .jstr t.val)),
    ("platform", r.platform.map (fun t => .jstr t.val)),
    ("legalCitation", r.legalCitation.map (fun t => .jstr t.val)),
    ("court", r.court.map (fun t => .jstr t.val)),
    ("jurisdiction", r.jurisdiction.map (fun t => .jstr t.val)),
    ("originalSource", r.originalSource.map (fun t => .jstr t.val)),
    ("note", r.note.map (fun t => .jstr t.val)),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)) ]

def encodeChicago18Record (r : Chicago18Record) : JsonVal :=
  .jobj (optFields (encodeChicago18RecordFields r))

def reqChicago18SectionField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError Chicago18Section :=
  match objField? kvs k with
  | some sv => decodeChicago18Section sv
  | none => .error (.missingField k)

def optOptWorkTitleFieldChicago18 (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option WorkTitle) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some tv => some <$> decodeWorkTitle tv

def decodeChicago18Record (v : JsonVal) : Except WireError Chicago18Record := do
  let kvs ← reqObj "record" v
  checkAllowedKeys chicago18RecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let chicagoSection ← reqChicago18SectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let date ← optDateStatusField kvs "date"
  let originalDate ← optPartialDateField kvs "originalDate"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let shortTitle ← optOptWorkTitleFieldChicago18 kvs "shortTitle"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let reviewedWorkTitle ← optOptWorkTitleFieldChicago18 kvs "reviewedWorkTitle"
  let reviewedAuthor ← optContributorsField kvs "reviewedAuthor"
  let edition ← optCleanField kvs "edition"
  let series ← optCleanField kvs "series"
  let volume ← optCleanField kvs "volume"
  let totalVolumes ← optCleanField kvs "totalVolumes"
  let issue ← optCleanField kvs "issue"
  let chapterNumber ← optCleanField kvs "chapterNumber"
  let locator ← optLocatorField kvs "locator"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let institution ← optCleanField kvs "institution"
  let conferenceName ← optCleanField kvs "conferenceName"
  let conferenceLocation ← optCleanField kvs "conferenceLocation"
  let conferenceDate ← optPartialDateField kvs "conferenceDate"
  let reportNumber ← optCleanField kvs "reportNumber"
  let version ← optCleanField kvs "version"
  let genre ← optCleanField kvs "genre"
  let medium ← optCleanField kvs "medium"
  let handle ← optCleanField kvs "handle"
  let platform ← optCleanField kvs "platform"
  let legalCitation ← optCleanField kvs "legalCitation"
  let court ← optCleanField kvs "court"
  let jurisdiction ← optCleanField kvs "jurisdiction"
  let originalSource ← optCleanField kvs "originalSource"
  let note ← optCleanField kvs "note"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  .ok { id, chicagoSection, creators, editors, translators, hasEtAl, date, originalDate,
        accessedDate, title, titlePreserveCase, shortTitle, containerTitle, reviewedWorkTitle,
        reviewedAuthor, edition, series, volume, totalVolumes, issue, chapterNumber, locator,
        publisher, publisherPlace, institution, conferenceName, conferenceLocation,
        conferenceDate, reportNumber, version, genre, medium, handle, platform, legalCitation,
        court, jurisdiction, originalSource, note, doi, url }

def encodeChicago18Document (doc : Chicago18Document) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr doc.system.code),
    ("records", .jarr (doc.records.map encodeChicago18Record)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeChicago18DocumentVal (v : JsonVal) : Except WireError Chicago18Document := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  let system ← match objField? kvs "style" with
    | some (.jstr s) =>
      match ChicagoSystem.parse s with
      | some sys => .ok sys
      | none => .error (.invalidValue "style" s)
    | some _ => .error (.invalidValue "style" "expected string")
    | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeChicago18Record rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { system, records, clusters }

def encodeChicago18DocumentJson (doc : Chicago18Document) : String :=
  printJson (encodeChicago18Document doc)

def decodeChicago18DocumentJson (b : JsonBounds) (raw : String) :
    Except WireError Chicago18Document := do
  let jv ← parseJson b raw
  decodeChicago18DocumentVal jv

def validChicago18Section : Chicago18Section → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedChicago18Code sid.chars && (Chicago18Section.parse sid.val).isNone
  | _ => true

def optTitleWithinLimitChicago18 : Option WorkTitle → Bool
  | none => true
  | some wt => workTitleCharCount wt <= maxTitleChars

def validChicago18RecordForWire (r : Chicago18Record) : Bool :=
  validChicago18Section r.chicagoSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  optTitleWithinLimitChicago18 r.shortTitle &&
  optTitleWithinLimitChicago18 r.reviewedWorkTitle &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinChicago18WireBounds (b : JsonBounds) (doc : Chicago18Document) : Bool :=
  let jv := encodeChicago18Document doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validChicago18RecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
