import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.HarvardAU
open CampCite.Export.WireCore

private def isAsciiAlnumOrUnderscore (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

def isUnsupportedHarvardAUCode (cs : List Char) : Bool :=
  let afterPrefix? :=
    if listHasPrefix cs "unsw_".toList then some (cs.drop 5)
    else if listHasPrefix cs "agps6_".toList then some (cs.drop 6)
    else if listHasPrefix cs "apa_".toList then some (cs.drop 4)
    else if listHasPrefix cs "aglc_".toList then some (cs.drop 5)
    else if listHasPrefix cs "unsupported_".toList then some (cs.drop 12)
    else none
  match afterPrefix? with
  | none => false
  | some rest => !rest.isEmpty && rest.all isAsciiAlnumOrUnderscore

def decodeHarvardAUSection (v : JsonVal) : Except WireError HarvardAUSection := do
  let ct ← reqClean "section" v
  match HarvardAUSection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedHarvardAUCode ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def harvardAURecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "otherContributors", "hasEtAl",
   "date", "conferenceDate", "title", "titlePreserveCase", "shortTitle", "translatedTitle",
   "containerTitle", "containerPreserveCase", "edition", "volume", "issue", "supplement",
   "articleNumber", "locator", "publisher", "publisherPlace", "institution", "archive",
   "archiveId", "reportNumber", "version", "genre", "descriptors", "handle", "partLabel",
   "conferenceName", "conferenceLocation", "jurisdiction", "legalCitation", "court",
   "doi", "url", "arxivId", "accessedDate", "isDynamicWeb", "inTextOnly", "secondaryOnly"]

def encodeHarvardAURecordFields (r : HarvardAURecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.harvardSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("otherContributors", if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("date", some (encodeDateStatus r.date)),
    ("conferenceDate", r.conferenceDate.map encodePartialDate),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("shortTitle", r.shortTitle.map encodeWorkTitle),
    ("translatedTitle", r.translatedTitle.map (fun t => .jstr t.val)),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("containerPreserveCase", if r.containerPreserveCase then some (.jbool true) else none),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("supplement", r.supplement.map (fun t => .jstr t.val)),
    ("articleNumber", r.articleNumber.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("publisherPlace", r.publisherPlace.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("archive", r.archive.map (fun t => .jstr t.val)),
    ("archiveId", r.archiveId.map (fun t => .jstr t.val)),
    ("reportNumber", r.reportNumber.map (fun t => .jstr t.val)),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("genre", r.genre.map (fun t => .jstr t.val)),
    ("descriptors", if r.descriptors.isEmpty then none else some (.jarr (r.descriptors.map (fun t => .jstr t.val)))),
    ("handle", r.handle.map (fun t => .jstr t.val)),
    ("partLabel", r.partLabel.map (fun t => .jstr t.val)),
    ("conferenceName", r.conferenceName.map (fun t => .jstr t.val)),
    ("conferenceLocation", r.conferenceLocation.map (fun t => .jstr t.val)),
    ("jurisdiction", r.jurisdiction.map (fun t => .jstr t.val)),
    ("legalCitation", r.legalCitation.map (fun t => .jstr t.val)),
    ("court", r.court.map (fun t => .jstr t.val)),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)),
    ("arxivId", r.arxivId.map (fun t => .jstr t.val)),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("isDynamicWeb", if r.isDynamicWeb then some (.jbool true) else none),
    ("inTextOnly", if r.inTextOnly then some (.jbool true) else none),
    ("secondaryOnly", if r.secondaryOnly then some (.jbool true) else none) ]

def encodeHarvardAURecord (r : HarvardAURecord) : JsonVal :=
  .jobj (optFields (encodeHarvardAURecordFields r))

def reqHarvardAUSectionField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError HarvardAUSection :=
  match objField? kvs k with
  | some sv => decodeHarvardAUSection sv
  | none => .error (.missingField k)

def optOptWorkTitleFieldAU (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option WorkTitle) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some tv => some <$> decodeWorkTitle tv

def optCleanListFieldAU (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (List CleanText) :=
  match objField? kvs k with
  | none | some .jnull => .ok []
  | some lv => decodeList k (reqClean k) lv

def decodeHarvardAURecord (v : JsonVal) : Except WireError HarvardAURecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys harvardAURecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let harvardSection ← reqHarvardAUSectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let otherContributors ← optContributorsField kvs "otherContributors"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let date ← optDateStatusField kvs "date"
  let conferenceDate ← optPartialDateField kvs "conferenceDate"
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let shortTitle ← optOptWorkTitleFieldAU kvs "shortTitle"
  let translatedTitle ← optCleanField kvs "translatedTitle"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let containerPreserveCase ← optBoolField kvs "containerPreserveCase" false
  let edition ← optCleanField kvs "edition"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let supplement ← optCleanField kvs "supplement"
  let articleNumber ← optCleanField kvs "articleNumber"
  let locator ← optLocatorField kvs "locator"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let institution ← optCleanField kvs "institution"
  let archive ← optCleanField kvs "archive"
  let archiveId ← optCleanField kvs "archiveId"
  let reportNumber ← optCleanField kvs "reportNumber"
  let version ← optCleanField kvs "version"
  let genre ← optCleanField kvs "genre"
  let descriptors ← optCleanListFieldAU kvs "descriptors"
  let handle ← optCleanField kvs "handle"
  let partLabel ← optCleanField kvs "partLabel"
  let conferenceName ← optCleanField kvs "conferenceName"
  let conferenceLocation ← optCleanField kvs "conferenceLocation"
  let jurisdiction ← optCleanField kvs "jurisdiction"
  let legalCitation ← optCleanField kvs "legalCitation"
  let court ← optCleanField kvs "court"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let arxivId ← optCleanField kvs "arxivId"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let isDynamicWeb ← optBoolField kvs "isDynamicWeb" false
  let inTextOnly ← optBoolField kvs "inTextOnly" false
  let secondaryOnly ← optBoolField kvs "secondaryOnly" false
  .ok { id, harvardSection, creators, editors, translators, otherContributors, hasEtAl, date,
        conferenceDate, title, titlePreserveCase, shortTitle, translatedTitle, containerTitle,
        containerPreserveCase, edition, volume, issue, supplement, articleNumber, locator,
        publisher, publisherPlace, institution, archive, archiveId, reportNumber, version,
        genre, descriptors, handle, partLabel, conferenceName, conferenceLocation,
        jurisdiction, legalCitation, court, doi, url, arxivId, accessedDate,
        isDynamicWeb, inTextOnly, secondaryOnly }

def encodeHarvardAUDocument (doc : HarvardAUDocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr "harvard_au"),
    ("records", .jarr (doc.records.map encodeHarvardAURecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeHarvardAUDocumentVal (v : JsonVal) : Except WireError HarvardAUDocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  match objField? kvs "style" with
  | some (.jstr "harvard_au") => .ok ()
  | some (.jstr s) => .error (.invalidValue "style" s)
  | some _ => .error (.invalidValue "style" "expected string")
  | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeHarvardAURecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters }

def encodeHarvardAUDocumentJson (doc : HarvardAUDocument) : String :=
  printJson (encodeHarvardAUDocument doc)

def decodeHarvardAUDocumentJson (b : JsonBounds) (raw : String) :
    Except WireError HarvardAUDocument := do
  let jv ← parseJson b raw
  decodeHarvardAUDocumentVal jv

def validHarvardAUSection : HarvardAUSection → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedHarvardAUCode sid.chars && (HarvardAUSection.parse sid.val).isNone
  | _ => true

def optTitleWithinLimitAU : Option WorkTitle → Bool
  | none => true
  | some wt => workTitleCharCount wt <= maxTitleChars

def validHarvardAURecordForWire (r : HarvardAURecord) : Bool :=
  validHarvardAUSection r.harvardSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  optTitleWithinLimitAU r.shortTitle &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinHarvardAUWireBounds (b : JsonBounds) (doc : HarvardAUDocument) : Bool :=
  let jv := encodeHarvardAUDocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validHarvardAURecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
