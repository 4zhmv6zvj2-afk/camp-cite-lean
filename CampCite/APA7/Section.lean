import CampCite.Core

namespace CampCite.APA7

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive APASection where
  | ch10_1_journal
  | ch10_2_book
  | explicitlyUnsupported (sid : CleanText)
  deriving DecidableEq, Repr

namespace APASection

def code : APASection → String
  | .ch10_1_journal => "10.1"
  | .ch10_2_book => "10.2"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option APASection
  | "10.1" => some .ch10_1_journal
  | "10.2" => some .ch10_2_book
  | _ => none

def isUnsupported : APASection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isStandaloneWork : APASection → Bool
  | .ch10_1_journal => false
  | .ch10_2_book => true
  | .explicitlyUnsupported _ => true

end APASection

/-- APA 7th record; omits `publisherPlace` by construction (dropped in APA 7th §9.29). -/
structure APARecord where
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

structure APADocument where
  records : List APARecord
  clusters : List CitationCluster
  deriving DecidableEq, Repr

namespace FormatNormalize

def normalizeOptionalFields (r : APARecord) : APARecord :=
  { r with
    translatedTitle := Core.FormatNormalize.optTrimNonBlank r.translatedTitle
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    volumeTitle := Core.FormatNormalize.optTrimNonBlank r.volumeTitle
    collectionTitle := Core.FormatNormalize.optTrimNonBlank r.collectionTitle
    edition := Core.FormatNormalize.optTrimNonBlank r.edition
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    supplement := Core.FormatNormalize.optTrimNonBlank r.supplement
    articleNumber := Core.FormatNormalize.optTrimNonBlank r.articleNumber
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    archive := Core.FormatNormalize.optTrimNonBlank r.archive
    archiveId := Core.FormatNormalize.optTrimNonBlank r.archiveId
    reportNumber := Core.FormatNormalize.optTrimNonBlank r.reportNumber
    version := Core.FormatNormalize.optTrimNonBlank r.version
    genre := Core.FormatNormalize.optTrimNonBlank r.genre
    descriptors := Core.FormatNormalize.optTrimNonBlank r.descriptors
    handle := Core.FormatNormalize.optTrimNonBlank r.handle
    partLabel := Core.FormatNormalize.optTrimNonBlank r.partLabel
    conferenceName := Core.FormatNormalize.optTrimNonBlank r.conferenceName
    conferenceLocation := Core.FormatNormalize.optTrimNonBlank r.conferenceLocation
    jurisdiction := Core.FormatNormalize.optTrimNonBlank r.jurisdiction
    legalCitation := Core.FormatNormalize.optTrimNonBlank r.legalCitation
    court := Core.FormatNormalize.optTrimNonBlank r.court
    arxivId := Core.FormatNormalize.optTrimNonBlank r.arxivId }

def normalizeRecord (r : APARecord) : APARecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor?
    otherContributors := r.otherContributors.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.APA7
