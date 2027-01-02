import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.Vancouver
open CampCite.Export.WireCore

private def isAsciiAlnumOrUnderscoreVancouver (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

def isArchaicVancouverCode (cs : List Char) : Bool :=
  cs == "CM06".toList || cs == "CM16".toList || cs == "CM17".toList ||
  cs == "CM19".toList || cs == "CM20".toList || cs == "CM21".toList

def isUnsupportedVancouverCode (cs : List Char) : Bool :=
  isArchaicVancouverCode cs ||
  if listHasPrefix cs "unsupported_".toList then
    let rest := cs.drop 12
    !rest.isEmpty && rest.all isAsciiAlnumOrUnderscoreVancouver
  else
    false

def decodeVancouverSection (v : JsonVal) : Except WireError VancouverSection := do
  let ct ← reqClean "section" v
  match VancouverSection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedVancouverCode ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def vancouverRecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "hasEtAl",
   "date", "updatedDate", "accessedDate", "eventDate",
   "title", "titlePreserveCase", "translatedTitle", "originalLanguage", "containerTitle",
   "edition", "series", "volume", "issue", "partLabel", "supplement", "articleNumber",
   "locator", "publisher", "publisherPlace", "institution", "eventName", "eventLocation",
   "reportNumber", "patentNumber", "patentCountry", "degreeType", "medium", "version",
   "repository", "legalCitation", "sectionColumn", "scale", "extent",
   "pmid", "pmcid", "doi", "url", "note"]

def encodeVancouverRecordFields (r : VancouverRecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.vancouverSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("date", some (encodeDateStatus r.date)),
    ("updatedDate", r.updatedDate.map encodePartialDate),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("eventDate", r.eventDate.map encodePartialDate),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("translatedTitle", r.translatedTitle.map (fun t => .jstr t.val)),
    ("originalLanguage", r.originalLanguage.map (fun t => .jstr t.val)),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("series", r.series.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("partLabel", r.partLabel.map (fun t => .jstr t.val)),
    ("supplement", r.supplement.map (fun t => .jstr t.val)),
    ("articleNumber", r.articleNumber.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("publisherPlace", r.publisherPlace.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("eventName", r.eventName.map (fun t => .jstr t.val)),
    ("eventLocation", r.eventLocation.map (fun t => .jstr t.val)),
    ("reportNumber", r.reportNumber.map (fun t => .jstr t.val)),
    ("patentNumber", r.patentNumber.map (fun t => .jstr t.val)),
    ("patentCountry", r.patentCountry.map (fun t => .jstr t.val)),
    ("degreeType", r.degreeType.map (fun t => .jstr t.val)),
    ("medium", r.medium.map (fun t => .jstr t.val)),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("repository", r.repository.map (fun t => .jstr t.val)),
    ("legalCitation", r.legalCitation.map (fun t => .jstr t.val)),
    ("sectionColumn", r.sectionColumn.map (fun t => .jstr t.val)),
    ("scale", r.scale.map (fun t => .jstr t.val)),
    ("extent", r.extent.map (fun t => .jstr t.val)),
    ("pmid", r.pmid.map (fun t => .jstr t.val)),
    ("pmcid", r.pmcid.map (fun t => .jstr t.val)),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)),
    ("note", r.note.map (fun t => .jstr t.val)) ]

def encodeVancouverRecord (r : VancouverRecord) : JsonVal :=
  .jobj (optFields (encodeVancouverRecordFields r))

def reqVancouverSectionField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError VancouverSection :=
  match objField? kvs k with
  | some sv => decodeVancouverSection sv
  | none => .error (.missingField k)

def decodeVancouverRecord (v : JsonVal) : Except WireError VancouverRecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys vancouverRecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let vancouverSection ← reqVancouverSectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let date ← optDateStatusField kvs "date"
  let updatedDate ← optPartialDateField kvs "updatedDate"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let eventDate ← optPartialDateField kvs "eventDate"
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let translatedTitle ← optCleanField kvs "translatedTitle"
  let originalLanguage ← optCleanField kvs "originalLanguage"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let edition ← optCleanField kvs "edition"
  let series ← optCleanField kvs "series"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let partLabel ← optCleanField kvs "partLabel"
  let supplement ← optCleanField kvs "supplement"
  let articleNumber ← optCleanField kvs "articleNumber"
  let locator ← optLocatorField kvs "locator"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let institution ← optCleanField kvs "institution"
  let eventName ← optCleanField kvs "eventName"
  let eventLocation ← optCleanField kvs "eventLocation"
  let reportNumber ← optCleanField kvs "reportNumber"
  let patentNumber ← optCleanField kvs "patentNumber"
  let patentCountry ← optCleanField kvs "patentCountry"
  let degreeType ← optCleanField kvs "degreeType"
  let medium ← optCleanField kvs "medium"
  let version ← optCleanField kvs "version"
  let repository ← optCleanField kvs "repository"
  let legalCitation ← optCleanField kvs "legalCitation"
  let sectionColumn ← optCleanField kvs "sectionColumn"
  let scale ← optCleanField kvs "scale"
  let extent ← optCleanField kvs "extent"
  let pmid ← optCleanField kvs "pmid"
  let pmcid ← optCleanField kvs "pmcid"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let note ← optCleanField kvs "note"
  .ok { id, vancouverSection, creators, editors, translators, hasEtAl, date, updatedDate,
        accessedDate, eventDate, title, titlePreserveCase, translatedTitle, originalLanguage,
        containerTitle, edition, series, volume, issue, partLabel, supplement, articleNumber,
        locator, publisher, publisherPlace, institution, eventName, eventLocation, reportNumber,
        patentNumber, patentCountry, degreeType, medium, version, repository, legalCitation,
        sectionColumn, scale, extent, pmid, pmcid, doi, url, note }

def encodeVancouverDocument (doc : VancouverDocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr "vancouver"),
    ("records", .jarr (doc.records.map encodeVancouverRecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeVancouverDocumentVal (v : JsonVal) : Except WireError VancouverDocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  match objField? kvs "style" with
  | some (.jstr "vancouver") => .ok ()
  | some (.jstr s) => .error (.invalidValue "style" s)
  | some _ => .error (.invalidValue "style" "expected string")
  | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeVancouverRecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters }

def encodeVancouverDocumentJson (doc : VancouverDocument) : String :=
  printJson (encodeVancouverDocument doc)

def decodeVancouverDocumentJson (b : JsonBounds) (raw : String) :
    Except WireError VancouverDocument := do
  let jv ← parseJson b raw
  decodeVancouverDocumentVal jv

def validVancouverSection : VancouverSection → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedVancouverCode sid.chars && (VancouverSection.parse sid.val).isNone
  | _ => true

def validVancouverRecordForWire (r : VancouverRecord) : Bool :=
  validVancouverSection r.vancouverSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinVancouverWireBounds (b : JsonBounds) (doc : VancouverDocument) : Bool :=
  let jv := encodeVancouverDocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validVancouverRecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
