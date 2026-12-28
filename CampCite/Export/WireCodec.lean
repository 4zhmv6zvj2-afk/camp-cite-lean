import CampCite.Core
import CampCite.CTR13.Section
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.CTR13
open CampCite.Export.WireCore

/-- Wire-level record accepting optional legacy `publisherPlace`, which CTR 13th ignores. -/
structure WireRecord where
  id : RecordId
  ctrSection : CTRSection
  creators : List Contributor := []
  editors : List Contributor := []
  date : DateStatus := .noDate
  title : WorkTitle := { tokens := [] }
  translatedTitle : Option CleanText := none
  containerTitle : Option ContainerTitle := none
  edition : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  series : Option CleanText := none
  identifier : Option CleanText := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  translator : Option CleanText := none
  originalLanguage : Option CleanText := none
  narrator : Option CleanText := none
  illustrator : Option CleanText := none
  reprintNote : Option CleanText := none
  formatTag : Option CleanText := none
  medium : Option CleanText := none
  recipient : Option CleanText := none
  jurisdiction : Option CleanText := none
  description : Option CleanText := none
  venue : Option CleanText := none
  eventDate : Option CleanText := none
  collectionName : Option CleanText := none
  locator : Option Locator := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  accessedDate : Option PartialDate := none
  inTextOnly : Bool := false
  deriving DecidableEq, Repr

/-- Maps wire input into CTR 13th kernel record, dropping `publisherPlace`. -/
def wireToCtrRecord (w : WireRecord) : CTRRecord :=
  { id := w.id
    ctrSection := w.ctrSection
    creators := w.creators
    editors := w.editors
    date := w.date
    title := w.title
    translatedTitle := w.translatedTitle
    containerTitle := w.containerTitle
    edition := w.edition
    volume := w.volume
    issue := w.issue
    series := w.series
    identifier := w.identifier
    publisher := w.publisher
    translator := w.translator
    originalLanguage := w.originalLanguage
    narrator := w.narrator
    illustrator := w.illustrator
    reprintNote := w.reprintNote
    formatTag := w.formatTag
    medium := w.medium
    recipient := w.recipient
    jurisdiction := w.jurisdiction
    description := w.description
    venue := w.venue
    eventDate := w.eventDate
    collectionName := w.collectionName
    locator := w.locator
    doi := w.doi
    url := w.url
    accessedDate := w.accessedDate
    inTextOnly := w.inTextOnly }

def ctrRecordToWire (r : CTRRecord) : WireRecord :=
  { id := r.id
    ctrSection := r.ctrSection
    creators := r.creators
    editors := r.editors
    date := r.date
    title := r.title
    translatedTitle := r.translatedTitle
    containerTitle := r.containerTitle
    edition := r.edition
    volume := r.volume
    issue := r.issue
    series := r.series
    identifier := r.identifier
    publisher := r.publisher
    publisherPlace := none
    translator := r.translator
    originalLanguage := r.originalLanguage
    narrator := r.narrator
    illustrator := r.illustrator
    reprintNote := r.reprintNote
    formatTag := r.formatTag
    medium := r.medium
    recipient := r.recipient
    jurisdiction := r.jurisdiction
    description := r.description
    venue := r.venue
    eventDate := r.eventDate
    collectionName := r.collectionName
    locator := r.locator
    doi := r.doi
    url := r.url
    accessedDate := r.accessedDate
    inTextOnly := r.inTextOnly }

def decodeSection (v : JsonVal) : Except WireError CTRSection := do
  let ct ← reqClean "section" v
  match CTRSection.parse ct.val with
  | some sec => .ok sec
  | none =>
    if listHasPrefix ct.chars ['G'] then
      .ok (.explicitlyUnsupported ct)
    else
      .error (.invalidValue "section" ct.val)

def recordAllowedKeys : List String :=
  ["id", "section", "creators", "editors", "date", "title", "translatedTitle",
   "containerTitle", "edition", "volume", "issue", "series", "identifier",
   "publisher", "publisherPlace", "translator", "originalLanguage", "narrator",
   "illustrator", "reprintNote", "formatTag", "medium", "recipient",
   "jurisdiction", "description", "venue", "eventDate", "collectionName",
   "locator", "doi", "url", "accessedDate", "inTextOnly"]

def encodeRecordFields (r : CTRRecord) : List (String × Option JsonVal) :=
  [ ("id", some (.jstr r.id.val)),
    ("section", some (.jstr r.ctrSection.code)),
    ("creators", if r.creators.isEmpty then none else some (.jarr (r.creators.map encodeContributor))),
    ("editors", if r.editors.isEmpty then none else some (.jarr (r.editors.map encodeContributor))),
    ("date", some (encodeDateStatus r.date)),
    ("title", some (encodeWorkTitle r.title)),
    ("translatedTitle", r.translatedTitle.map (fun t => .jstr t.val)),
    ("containerTitle", r.containerTitle.map (fun c => .jstr c.text.val)),
    ("edition", r.edition.map (fun t => .jstr t.val)),
    ("volume", r.volume.map (fun t => .jstr t.val)),
    ("issue", r.issue.map (fun t => .jstr t.val)),
    ("series", r.series.map (fun t => .jstr t.val)),
    ("identifier", r.identifier.map (fun t => .jstr t.val)),
    ("publisher", r.publisher.map (fun t => .jstr t.val)),
    ("translator", r.translator.map (fun t => .jstr t.val)),
    ("originalLanguage", r.originalLanguage.map (fun t => .jstr t.val)),
    ("narrator", r.narrator.map (fun t => .jstr t.val)),
    ("illustrator", r.illustrator.map (fun t => .jstr t.val)),
    ("reprintNote", r.reprintNote.map (fun t => .jstr t.val)),
    ("formatTag", r.formatTag.map (fun t => .jstr t.val)),
    ("medium", r.medium.map (fun t => .jstr t.val)),
    ("recipient", r.recipient.map (fun t => .jstr t.val)),
    ("jurisdiction", r.jurisdiction.map (fun t => .jstr t.val)),
    ("description", r.description.map (fun t => .jstr t.val)),
    ("venue", r.venue.map (fun t => .jstr t.val)),
    ("eventDate", r.eventDate.map (fun t => .jstr t.val)),
    ("collectionName", r.collectionName.map (fun t => .jstr t.val)),
    ("locator", r.locator.map encodeLocator),
    ("doi", r.doi.map (fun u => .jstr u.raw.val)),
    ("url", r.url.map (fun u => .jstr u.raw.val)),
    ("accessedDate", r.accessedDate.map encodePartialDate),
    ("inTextOnly", if r.inTextOnly then some (.jbool true) else none) ]

def encodeRecord (r : CTRRecord) : JsonVal :=
  .jobj (optFields (encodeRecordFields r))

def reqSectionField (kvs : List (String × JsonVal)) (k : String) : Except WireError CTRSection :=
  match objField? kvs k with
  | some sv => decodeSection sv
  | none => .error (.missingField k)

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

def optLocatorField (kvs : List (String × JsonVal)) (k : String) :
    Except WireError (Option Locator) :=
  match objField? kvs k with
  | none | some .jnull => .ok none
  | some lv => some <$> decodeLocator lv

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

def decodeWireRecord (v : JsonVal) : Except WireError WireRecord := do
  let kvs ← reqObj "record" v
  checkAllowedKeys recordAllowedKeys kvs
  let id ← reqCleanField kvs "id"
  let ctrSection ← reqSectionField kvs "section"
  let creators ← optContributorsField kvs "creators"
  let editors ← optContributorsField kvs "editors"
  let date ← optDateStatusField kvs "date"
  let title ← optWorkTitleField kvs "title"
  let translatedTitle ← optCleanField kvs "translatedTitle"
  let containerTitle := (← optCleanField kvs "containerTitle").map (fun t => { text := t })
  let edition ← optCleanField kvs "edition"
  let volume ← optCleanField kvs "volume"
  let issue ← optCleanField kvs "issue"
  let series ← optCleanField kvs "series"
  let identifier ← optCleanField kvs "identifier"
  let publisher ← optCleanField kvs "publisher"
  let publisherPlace ← optCleanField kvs "publisherPlace"
  let translator ← optCleanField kvs "translator"
  let originalLanguage ← optCleanField kvs "originalLanguage"
  let narrator ← optCleanField kvs "narrator"
  let illustrator ← optCleanField kvs "illustrator"
  let reprintNote ← optCleanField kvs "reprintNote"
  let formatTag ← optCleanField kvs "formatTag"
  let medium ← optCleanField kvs "medium"
  let recipient ← optCleanField kvs "recipient"
  let jurisdiction ← optCleanField kvs "jurisdiction"
  let description ← optCleanField kvs "description"
  let venue ← optCleanField kvs "venue"
  let eventDate ← optCleanField kvs "eventDate"
  let collectionName ← optCleanField kvs "collectionName"
  let locator ← optLocatorField kvs "locator"
  let doi ← optDoiField kvs "doi"
  let url ← optUrlField kvs "url"
  let accessedDate ← optPartialDateField kvs "accessedDate"
  let inTextOnly ← optBoolField kvs "inTextOnly" false
  .ok { id, ctrSection, creators, editors, date, title, translatedTitle, containerTitle,
        edition, volume, issue, series, identifier, publisher, publisherPlace, translator,
        originalLanguage, narrator, illustrator, reprintNote, formatTag, medium, recipient,
        jurisdiction, description, venue, eventDate, collectionName, locator, doi, url,
        accessedDate, inTextOnly }

def decodeRecord (v : JsonVal) : Except WireError CTRRecord :=
  wireToCtrRecord <$> decodeWireRecord v

def encodeDocument (doc : CitationDocument) : JsonVal :=
  .jobj [
    ("schemaVersion", .jnat 1),
    ("records", .jarr (doc.records.map encodeRecord)),
    ("clusters", .jarr (doc.clusters.map encodeCluster)),
    ("listAllAuthorsInRefs", .jbool doc.listAllAuthorsInRefs),
    ("strictAccessedDate", .jbool doc.strictAccessedDate),
    ("forceAccessedWithDoi", .jbool doc.forceAccessedWithDoi)
  ]

def decodeDocumentVal (v : JsonVal) : Except WireError CitationDocument := do
  let kvs ← reqObj "document" v
  checkAllowedKeys
    ["schemaVersion", "records", "clusters", "listAllAuthorsInRefs", "strictAccessedDate", "forceAccessedWithDoi"]
    kvs
  match objField? kvs "schemaVersion" with
  | none => .ok ()
  | some (.jnat 1) => .ok ()
  | some _ => .error (.invalidValue "schemaVersion" "expected 1")
  let records ← match objField? kvs "records" with
    | some rv => decodeList "records" decodeRecord rv
    | none => .error (.missingField "records")
  let clusters ← match objField? kvs "clusters" with
    | none | some .jnull => .ok []
    | some cv => decodeList "clusters" decodeCluster cv
  let listAllAuthorsInRefs ← optBoolField kvs "listAllAuthorsInRefs" true
  let strictAccessedDate ← optBoolField kvs "strictAccessedDate" false
  let forceAccessedWithDoi ← optBoolField kvs "forceAccessedWithDoi" false
  if totalClusterItems clusters > maxTotalClusterItems then
    .error .collectionTooLarge
  else
    .ok { records, clusters, listAllAuthorsInRefs, strictAccessedDate, forceAccessedWithDoi }

def encodeDocumentJson (doc : CitationDocument) : String :=
  printJson (encodeDocument doc)

def decodeDocumentJson (b : JsonBounds) (raw : String) : Except WireError CitationDocument := do
  let jv ← parseJson b raw
  decodeDocumentVal jv

def encodePlanJson (plan : DocumentPlan) : String :=
  printJson (encodePlan plan)

def wireErrorCode : WireError → String
  | .inputTooLarge => "INPUT_TOO_LARGE"
  | .outputTooLarge => "OUTPUT_TOO_LARGE"
  | .depthExceeded => "DEPTH_EXCEEDED"
  | .stringTooLong => "STRING_TOO_LONG"
  | .collectionTooLarge => "COLLECTION_TOO_LARGE"
  | .duplicateKey _ => "DUPLICATE_KEY"
  | .unknownField _ => "UNKNOWN_FIELD"
  | .missingField _ => "MISSING_FIELD"
  | .invalidSyntax _ => "INVALID_SYNTAX"
  | .invalidEscape _ => "INVALID_ESCAPE"
  | .invalidCleanText _ => "INVALID_CLEAN_TEXT"
  | .invalidUrl _ => "INVALID_URL"
  | .invalidValue _ _ => "INVALID_VALUE"

def truncatePreview (maxChars : Nat) (s : String) : String :=
  let cs := s.toList
  if cs.length <= maxChars then s
  else String.ofList (cs.take maxChars) ++ "..."

def wireErrorMessage : WireError → String
  | .inputTooLarge => "Input exceeds maximum allowed byte length."
  | .outputTooLarge => "Rendered output exceeds maximum allowed byte length."
  | .depthExceeded => "JSON nesting exceeds maximum allowed depth."
  | .stringTooLong => "JSON string exceeds maximum allowed length."
  | .collectionTooLarge => "JSON array or object exceeds maximum allowed element count."
  | .duplicateKey k => "Duplicate JSON object key: " ++ truncatePreview 128 k
  | .unknownField f => "Unknown JSON field: " ++ truncatePreview 128 f
  | .missingField f => "Missing required JSON field: " ++ truncatePreview 128 f
  | .invalidSyntax d => "Invalid JSON syntax: " ++ truncatePreview 128 d
  | .invalidEscape d => "Invalid JSON escape: " ++ truncatePreview 128 d
  | .invalidCleanText f => "Forbidden control or BiDi character in field: " ++ truncatePreview 128 f
  | .invalidUrl f => "Invalid or unnormalized URL in field: " ++ truncatePreview 128 f
  | .invalidValue f d =>
    "Invalid value for field '" ++ truncatePreview 128 f ++ "': " ++ truncatePreview 128 d

def encodeWireErrorJson (e : WireError) : String :=
  printJson (.jobj [("error", .jstr (wireErrorCode e)), ("message", .jstr (wireErrorMessage e))])

def validSection : CTRSection → Bool
  | .explicitlyUnsupported sid =>
    listHasPrefix sid.chars ['G'] && (CTRSection.parse sid.val).isNone
  | _ => true

def validRecordForWire (r : CTRRecord) : Bool :=
  validSection r.ctrSection &&
  workTitleCharCount r.title <= maxTitleChars &&
  match r.doi with
  | none => true
  | some u => u.isValidDoi

def withinWireBounds (b : JsonBounds) (doc : CitationDocument) : Bool :=
  let jv := encodeDocument doc
  (printJson jv).utf8ByteSize <= b.maxBytes &&
  jsonWellFormed b b.maxDepth jv &&
  doc.records.all validRecordForWire &&
  totalClusterItems doc.clusters <= maxTotalClusterItems

end CampCite.Export
