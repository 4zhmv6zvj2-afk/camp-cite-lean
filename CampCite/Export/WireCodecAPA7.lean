import CampCite.Core
import CampCite.APA7.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.APA7
open CampCite.Export.WireCore

/-- Wire-level APA 7th record accepting legacy `publisherPlace`, which APA 7th §9.29 drops. -/
structure WireAPARecord where
  id : RecordId
  apaSection : APASection
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  otherContributors : List Contributor := []
  hasEtAl : Bool := false
  date : DateStatus := .noDate
  originalDate : Option PartialDate := none
  originalTitle : Option WorkTitle := none
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  shortTitle : Option WorkTitle := none
  translatedTitle : Option CleanText := none
  containerTitle : Option ContainerTitle := none
  containerPreserveCase : Bool := false
  volumeTitle : Option CleanText := none
  volumeTitlePreserveCase : Bool := false
  collectionTitle : Option CleanText := none
  edition : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  supplement : Option CleanText := none
  articleNumber : Option CleanText := none
  locator : Option Locator := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  institution : Option CleanText := none
  archive : Option CleanText := none
  archiveId : Option CleanText := none
  reportNumber : Option CleanText := none
  version : Option CleanText := none
  genre : Option CleanText := none
  descriptors : Option CleanText := none
  handle : Option CleanText := none
  partLabel : Option CleanText := none
  conferenceName : Option CleanText := none
  conferenceLocation : Option CleanText := none
  jurisdiction : Option CleanText := none
  legalCitation : Option CleanText := none
  court : Option CleanText := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  arxivId : Option CleanText := none
  accessedDate : Option PartialDate := none
  isDynamicWeb : Bool := false
  inTextOnly : Bool := false
  deriving DecidableEq, Repr

def wireToApaRecord (w : WireAPARecord) : APARecord :=
  { id := w.id
    apaSection := w.apaSection
    creators := w.creators
    editors := w.editors
    translators := w.translators
    otherContributors := w.otherContributors
    hasEtAl := w.hasEtAl
    date := w.date
    originalDate := w.originalDate
    originalTitle := w.originalTitle
    title := w.title
    titlePreserveCase := w.titlePreserveCase
    shortTitle := w.shortTitle
    translatedTitle := w.translatedTitle
    containerTitle := w.containerTitle
    containerPreserveCase := w.containerPreserveCase
    volumeTitle := w.volumeTitle
    volumeTitlePreserveCase := w.volumeTitlePreserveCase
    collectionTitle := w.collectionTitle
    edition := w.edition
    volume := w.volume
    issue := w.issue
    supplement := w.supplement
    articleNumber := w.articleNumber
    locator := w.locator
    publisher := w.publisher
    institution := w.institution
    archive := w.archive
    archiveId := w.archiveId
    reportNumber := w.reportNumber
    version := w.version
    genre := w.genre
    descriptors := w.descriptors
    handle := w.handle
    partLabel := w.partLabel
    conferenceName := w.conferenceName
    conferenceLocation := w.conferenceLocation
    jurisdiction := w.jurisdiction
    legalCitation := w.legalCitation
    court := w.court
    doi := w.doi
    url := w.url
    arxivId := w.arxivId
    accessedDate := w.accessedDate
    isDynamicWeb := w.isDynamicWeb
    inTextOnly := w.inTextOnly }

def apaRecordToWire (r : APARecord) : WireAPARecord :=
  { id := r.id
    apaSection := r.apaSection
    creators := r.creators
    editors := r.editors
    translators := r.translators
    otherContributors := r.otherContributors
    hasEtAl := r.hasEtAl
    date := r.date
    originalDate := r.originalDate
    originalTitle := r.originalTitle
    title := r.title
    titlePreserveCase := r.titlePreserveCase
    shortTitle := r.shortTitle
    translatedTitle := r.translatedTitle
    containerTitle := r.containerTitle
    containerPreserveCase := r.containerPreserveCase
    volumeTitle := r.volumeTitle
    volumeTitlePreserveCase := r.volumeTitlePreserveCase
    collectionTitle := r.collectionTitle
    edition := r.edition
    volume := r.volume
    issue := r.issue
    supplement := r.supplement
    articleNumber := r.articleNumber
    locator := r.locator
    publisher := r.publisher
    publisherPlace := none
    institution := r.institution
    archive := r.archive
    archiveId := r.archiveId
    reportNumber := r.reportNumber
    version := r.version
    genre := r.genre
    descriptors := r.descriptors
    handle := r.handle
    partLabel := r.partLabel
    conferenceName := r.conferenceName
    conferenceLocation := r.conferenceLocation
    jurisdiction := r.jurisdiction
    legalCitation := r.legalCitation
    court := r.court
    doi := r.doi
    url := r.url
    arxivId := r.arxivId
    accessedDate := r.accessedDate
    isDynamicWeb := r.isDynamicWeb
    inTextOnly := r.inTextOnly }

def isUnsupportedAPACode (cs : List Char) : Bool :=
  listHasPrefix cs ['1', '0', '.'] || listHasPrefix cs ['1', '1', '.']

def decodeAPASection (v : JsonVal) : Except WireError APASection := do
  let ct ← reqClean "section" v
  match APASection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if isUnsupportedAPACode ct.chars then .ok (.explicitlyUnsupported ct)
    else .error (.invalidValue "section" ct.val)

def apaRecordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "translators", "otherContributors", "hasEtAl",
   "date", "originalDate", "originalTitle", "title", "titlePreserveCase", "shortTitle",
   "translatedTitle", "containerTitle", "containerPreserveCase", "volumeTitle",
   "volumeTitlePreserveCase", "collectionTitle", "edition", "volume", "issue", "supplement",
   "articleNumber", "locator", "publisher", "publisherPlace", "institution", "archive",
   "archiveId", "reportNumber", "version", "genre", "descriptors", "handle", "partLabel",
   "conferenceName", "conferenceLocation", "jurisdiction", "legalCitation", "court",
   "doi", "url", "arxivId", "accessedDate", "isDynamicWeb", "inTextOnly"]

def encodeAPARecordFields (r : APARecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.apaSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("translators", if r.translators.isEmpty then none else some (.jarr (r.translators.map encodeContributor))),
    ("otherContributors", if r.otherContributors.isEmpty then none else some (.jarr (r.otherContributors.map encodeContributor))),
    ("hasEtAl", if r.hasEtAl then some (.jbool true) else none),
    ("date", some (encodeDateStatus r.date)),
    ("originalDate", r.originalDate.map encodePartialDate),
    ("originalTitle", r.originalTitle.map encodeWorkTitle),
    ("title", some (encodeWorkTitle r.title)),
    ("titlePreserveCase", if r.titlePreserveCase then some (.jbool true) else none),
    ("shortTitle", r.shortTitle.map encodeWorkTitle),
    ("translatedTitle", r.translatedTitle.map (fun t => .jstr t.val)),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("containerPreserveCase", if r.containerPreserveCase then some (.jbool true) else none),
    ("volumeTitle", r.volumeTitle.map (fun t => .jstr t.val)),
    ("volumeTitlePreserveCase", if r.volumeTitlePreserveCase then some (.jbool true) else none),
    ("collectionTitle", r.collectionTitle.map (fun t => .jstr t.val)),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("supplement", r.supplement.map (fun t => .jstr t.val)),
    ("articleNumber", r.articleNumber.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("institution", r.institution.map (fun t => .jstr t.val)),
    ("archive", r.archive.map (fun t => .jstr t.val)),
    ("archiveId", r.archiveId.map (fun t => .jstr t.val)),
    ("reportNumber", r.reportNumber.map (fun t => .jstr t.val)),
    ("version", r.version.map (fun t => .jstr t.val)),
    ("genre", r.genre.map (fun t => .jstr t.val)),
    ("descriptors", r.descriptors.map (fun t => .jstr t.val)),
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
    ("inTextOnly", if r.inTextOnly then some (.jbool true) else none) ]

def encodeAPARecord (r : APARecord) : JsonVal :=
  .jobj (optFields (encodeAPARecordFields r))

def reqAPASectionField (kvs : List (String × JsonVal)) (k : String) : Except WireError APASection :=
  match objField? kvs k with
  | some sv => decodeAPASection sv
  | none => .error (.missingField k)

def optOptWorkTitleField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option WorkTitle) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some tv => some <$> decodeWorkTitle tv

def decodeWireAPARecord (v : JsonVal) : Except WireError WireAPARecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys apaRecordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let apaSection ← reqAPASectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let translators ← optContributorsField kvs "translators"
  let otherContributors ← optContributorsField kvs "otherContributors"
  let hasEtAl ← optBoolField kvs "hasEtAl" false
  let date ← optDateStatusField kvs "date"
  let originalDate ← optPartialDateField kvs "originalDate"
  let originalTitle ← optOptWorkTitleField kvs "originalTitle"
  let title ← optWorkTitleField kvs "title"
  let titlePreserveCase ← optBoolField kvs "titlePreserveCase" false
  let shortTitle ← optOptWorkTitleField kvs "shortTitle"
  let translatedTitle ← optCleanField kvs "translatedTitle"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let containerPreserveCase ← optBoolField kvs "containerPreserveCase" false
  let volumeTitle ← optCleanField kvs "volumeTitle"
  let volumeTitlePreserveCase ← optBoolField kvs "volumeTitlePreserveCase" false
  let collectionTitle ← optCleanField kvs "collectionTitle"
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
  let descriptors ← optCleanField kvs "descriptors"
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
  .ok { id, apaSection, creators, editors, translators, otherContributors, hasEtAl, date,
        originalDate, originalTitle, title, titlePreserveCase, shortTitle, translatedTitle,
        containerTitle, containerPreserveCase, volumeTitle, volumeTitlePreserveCase,
        collectionTitle, edition, volume, issue, supplement, articleNumber, locator,
        publisher, publisherPlace, institution, archive, archiveId, reportNumber, version,
        genre, descriptors, handle, partLabel, conferenceName, conferenceLocation,
        jurisdiction, legalCitation, court, doi, url, arxivId, accessedDate,
        isDynamicWeb, inTextOnly }

def decodeAPARecord (v : JsonVal) : Except WireError APARecord :=
  wireToApaRecord <$> decodeWireAPARecord v

def encodeAPADocument (doc : APADocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("style", .jstr "apa7"),
    ("records", .jarr (doc.records.map encodeAPARecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster))
  ]

def decodeAPADocumentVal (v : JsonVal) : Except WireError APADocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys ["schemaVersion", "style", "records", "clusters"] kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  match objField? kvs "style" with
  | some (.jstr "apa7") => .ok ()
  | some (.jstr s) => .error (.invalidValue "style" s)
  | some _ => .error (.invalidValue "style" "expected string")
  | none => .error (.missingField "style")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeAPARecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters }

def encodeAPADocumentJson (doc : APADocument) : String :=
  printJson (encodeAPADocument doc)

def decodeAPADocumentJson (b : JsonBounds) (raw : String) : Except WireError APADocument := do
  let jv ← parseJson b raw
  decodeAPADocumentVal jv

def validAPASection : APASection → Bool
  | .explicitlyUnsupported sid =>
    isUnsupportedAPACode sid.chars && (APASection.parse sid.val).isNone
  | _ => true

def optTitleWithinLimit : Option WorkTitle → Bool
  | none => true
  | some wt => workTitleCharCount wt <= maxTitleChars

def validAPARecordForWire (r : APARecord) : Bool :=
  validAPASection r.apaSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  optTitleWithinLimit r.originalTitle &&
  optTitleWithinLimit r.shortTitle &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinAPAWireBounds (b : JsonBounds) (doc : APADocument) : Bool :=
  let jv := encodeAPADocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validAPARecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
