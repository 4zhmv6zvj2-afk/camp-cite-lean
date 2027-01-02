import CampCite.Core
import CampCite.IEEE.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.IEEE
open CampCite.Export.WireCore

private def isAsciiAlnumOrUnderscoreIEEE (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

def isUnsupportedIEEECode (cs : List Char) : Bool :=
  if listHasPrefix cs "unsupported_".toList then
    let rest := cs.drop 12
    !rest.isEmpty && rest.all isAsciiAlnumOrUnderscoreIEEE
  else
    false

def decodeIEEESection (v : JsonVal) : Except WireError IEEESection := do
  let ct ← reqClean "section" v
  match IEEESection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedIEEECode ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def encodeIEEEPubStatus (ps : IEEEPubStatus) : JsonVal :=
  .jstr ps.code

def decodeIEEEPubStatus (v : JsonVal) : Except WireError IEEEPubStatus := do
  let s ← reqStr "pubStatus" v
  match IEEEPubStatus.parse s with
  | some ps => .ok ps
  | none => .error (.invalidValue "pubStatus" s)

def optPubStatusField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option IEEEPubStatus) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some v => some <$> decodeIEEEPubStatus v

def ieeeRecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "hasEtAl",
   "date", "conferenceDate", "accessedDate", "pubStatus",
   "title", "titlePreserveCase", "shortTitle", "translatedTitle", "originalLanguage", "containerTitle",
   "edition", "series", "volume", "issue", "partLabel", "chapterNumber", "sectionNumber",
   "articleNumber", "locator", "publisher", "publisherPlace", "institution", "department",
   "conferenceName", "conferenceLocation", "reportNumber", "paperNumber", "patentNumber",
   "standardNumber", "version", "repository", "medium", "genre", "courseCode", "semester",
   "arxivId", "legalCitation", "court", "jurisdiction", "note", "doi", "url", "useDoiUrl"]

def encodeIEEERecordFields (r : IEEERecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.ieeeSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("date", some (encodeDateStatus r.date)),
    ("conferenceDate", r.conferenceDate.map encodePartialDate),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("pubStatus", r.pubStatus.map encodeIEEEPubStatus),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("shortTitle", r.shortTitle.map encodeWorkTitle),
    ("translatedTitle", r.translatedTitle.map (fun t => .jstr t.val)),
    ("originalLanguage", r.originalLanguage.map (fun t => .jstr t.val)),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("series", r.series.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("partLabel", r.partLabel.map (fun t => .jstr t.val)),
    ("chapterNumber", r.chapterNumber.map (fun t => .jstr t.val)),
    ("sectionNumber", r.sectionNumber.map (fun t => .jstr t.val)),
    ("articleNumber", r.articleNumber.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("publisherPlace", r.publisherPlace.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("department", r.department.map (fun t => .jstr t.val)),
    ("conferenceName", r.conferenceName.map (fun t => .jstr t.val)),
    ("conferenceLocation", r.conferenceLocation.map (fun t => .jstr t.val)),
    ("reportNumber", r.reportNumber.map (fun t => .jstr t.val)),
    ("paperNumber", r.paperNumber.map (fun t => .jstr t.val)),
    ("patentNumber", r.patentNumber.map (fun t => .jstr t.val)),
    ("standardNumber", r.standardNumber.map (fun t => .jstr t.val)),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("repository", r.repository.map (fun t => .jstr t.val)),
    ("medium", r.medium.map (fun t => .jstr t.val)),
    ("genre", r.genre.map (fun t => .jstr t.val)),
    ("courseCode", r.courseCode.map (fun t => .jstr t.val)),
    ("semester", r.semester.map (fun t => .jstr t.val)),
    ("arxivId", r.arxivId.map (fun t => .jstr t.val)),
    ("legalCitation", r.legalCitation.map (fun t => .jstr t.val)),
    ("court", r.court.map (fun t => .jstr t.val)),
    ("jurisdiction", r.jurisdiction.map (fun t => .jstr t.val)),
    ("note", r.note.map (fun t => .jstr t.val)),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)),
    ("useDoiUrl", if r.useDoiUrl then some (.jbool true) else none) ]

def encodeIEEERecord (r : IEEERecord) : JsonVal :=
  .jobj (optFields (encodeIEEERecordFields r))

def reqIEEESectionField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError IEEESection :=
  match objField? kvs k with
  | some sv => decodeIEEESection sv
  | none => .error (.missingField k)

def optOptWorkTitleFieldIEEE (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option WorkTitle) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some tv => some <$> decodeWorkTitle tv

def decodeIEEERecord (v : JsonVal) : Except WireError IEEERecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys ieeeRecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let ieeeSection ← reqIEEESectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let date ← optDateStatusField kvs "date"
  let conferenceDate ← optPartialDateField kvs "conferenceDate"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let pubStatus ← optPubStatusField kvs "pubStatus"
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let shortTitle ← optOptWorkTitleFieldIEEE kvs "shortTitle"
  let translatedTitle ← optCleanField kvs "translatedTitle"
  let originalLanguage ← optCleanField kvs "originalLanguage"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let edition ← optCleanField kvs "edition"
  let series ← optCleanField kvs "series"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let partLabel ← optCleanField kvs "partLabel"
  let chapterNumber ← optCleanField kvs "chapterNumber"
  let sectionNumber ← optCleanField kvs "sectionNumber"
  let articleNumber ← optCleanField kvs "articleNumber"
  let locator ← optLocatorField kvs "locator"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let institution ← optCleanField kvs "institution"
  let department ← optCleanField kvs "department"
  let conferenceName ← optCleanField kvs "conferenceName"
  let conferenceLocation ← optCleanField kvs "conferenceLocation"
  let reportNumber ← optCleanField kvs "reportNumber"
  let paperNumber ← optCleanField kvs "paperNumber"
  let patentNumber ← optCleanField kvs "patentNumber"
  let standardNumber ← optCleanField kvs "standardNumber"
  let version ← optCleanField kvs "version"
  let repository ← optCleanField kvs "repository"
  let medium ← optCleanField kvs "medium"
  let genre ← optCleanField kvs "genre"
  let courseCode ← optCleanField kvs "courseCode"
  let semester ← optCleanField kvs "semester"
  let arxivId ← optCleanField kvs "arxivId"
  let legalCitation ← optCleanField kvs "legalCitation"
  let court ← optCleanField kvs "court"
  let jurisdiction ← optCleanField kvs "jurisdiction"
  let note ← optCleanField kvs "note"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let useDoiUrl ← optBoolField kvs "useDoiUrl" false
  .ok { id, ieeeSection, creators, editors, translators, hasEtAl, date, conferenceDate,
        accessedDate, pubStatus, title, titlePreserveCase, shortTitle, translatedTitle,
        originalLanguage, containerTitle, edition, series, volume, issue, partLabel,
        chapterNumber, sectionNumber, articleNumber, locator, publisher, publisherPlace,
        institution, department, conferenceName, conferenceLocation, reportNumber,
        paperNumber, patentNumber, standardNumber, version, repository, medium, genre,
        courseCode, semester, arxivId, legalCitation, court, jurisdiction, note, doi, url,
        useDoiUrl }

def encodeIEEEDocument (doc : IEEEDocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr "ieee"),
    ("records", .jarr (doc.records.map encodeIEEERecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeIEEEDocumentVal (v : JsonVal) : Except WireError IEEEDocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  match objField? kvs "style" with
  | some (.jstr "ieee") => .ok ()
  | some (.jstr s) => .error (.invalidValue "style" s)
  | some _ => .error (.invalidValue "style" "expected string")
  | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeIEEERecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters }

def encodeIEEEDocumentJson (doc : IEEEDocument) : String :=
  printJson (encodeIEEEDocument doc)

def decodeIEEEDocumentJson (b : JsonBounds) (raw : String) :
    Except WireError IEEEDocument := do
  let jv ← parseJson b raw
  decodeIEEEDocumentVal jv

def validIEEESection : IEEESection → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedIEEECode sid.chars && (IEEESection.parse sid.val).isNone
  | _ => true

def optTitleWithinLimitIEEE : Option WorkTitle → Bool
  | none => true
  | some wt => workTitleCharCount wt <= maxTitleChars

def validIEEERecordForWire (r : IEEERecord) : Bool :=
  validIEEESection r.ieeeSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  optTitleWithinLimitIEEE r.shortTitle &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinIEEEWireBounds (b : JsonBounds) (doc : IEEEDocument) : Bool :=
  let jv := encodeIEEEDocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validIEEERecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
