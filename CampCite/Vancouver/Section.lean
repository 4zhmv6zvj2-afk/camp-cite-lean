import CampCite.Core

namespace CampCite.Vancouver

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive VancouverBasis where
  | citingMedicine
  | unsupported
  deriving DecidableEq, Repr

def VancouverBasis.code : VancouverBasis → String
  | .citingMedicine => "citing_medicine_2e"
  | .unsupported => "unsupported"

inductive VancouverSection where
  | ch01_journal
  | ch02_book
  | ch02_book_chapter
  | ch02_edited_book
  | ch03_conference_proceedings
  | ch03_conference_paper
  | ch04_report
  | ch05_thesis
  | ch07_patent
  | ch08_newspaper
  | ch09_map
  | ch10_legal
  | ch11_forthcoming
  | ch12_meeting_paper
  | ch13_personal_comm
  | ch14_preprint
  | ch15_audiovisual
  | ch18_electronic_disk
  | ch22_online_book
  | ch22_online_book_chapter
  | ch23_online_journal
  | ch24_dataset
  | ch24_software
  | ch25_website
  | ch25_website_part
  | ch26_blog
  | ch26_email_list
  | explicitlyUnsupported (sectionId : CleanText)
  deriving DecidableEq, Repr

namespace VancouverSection

def code : VancouverSection → String
  | .ch01_journal => "CM01"
  | .ch02_book => "CM02"
  | .ch02_book_chapter => "CM02_chapter"
  | .ch02_edited_book => "CM02_edited"
  | .ch03_conference_proceedings => "CM03_proceedings"
  | .ch03_conference_paper => "CM03_paper"
  | .ch04_report => "CM04"
  | .ch05_thesis => "CM05"
  | .ch07_patent => "CM07"
  | .ch08_newspaper => "CM08"
  | .ch09_map => "CM09"
  | .ch10_legal => "CM10"
  | .ch11_forthcoming => "CM11"
  | .ch12_meeting_paper => "CM12"
  | .ch13_personal_comm => "CM13"
  | .ch14_preprint => "CM14"
  | .ch15_audiovisual => "CM15"
  | .ch18_electronic_disk => "CM18"
  | .ch22_online_book => "CM22"
  | .ch22_online_book_chapter => "CM22_chapter"
  | .ch23_online_journal => "CM23"
  | .ch24_dataset => "CM24_dataset"
  | .ch24_software => "CM24_software"
  | .ch25_website => "CM25"
  | .ch25_website_part => "CM25_part"
  | .ch26_blog => "CM26_blog"
  | .ch26_email_list => "CM26_email"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option VancouverSection
  | "CM01" => some .ch01_journal
  | "CM02" => some .ch02_book
  | "CM02_chapter" => some .ch02_book_chapter
  | "CM02_edited" => some .ch02_edited_book
  | "CM03_proceedings" => some .ch03_conference_proceedings
  | "CM03_paper" => some .ch03_conference_paper
  | "CM04" => some .ch04_report
  | "CM05" => some .ch05_thesis
  | "CM07" => some .ch07_patent
  | "CM08" => some .ch08_newspaper
  | "CM09" => some .ch09_map
  | "CM10" => some .ch10_legal
  | "CM11" => some .ch11_forthcoming
  | "CM12" => some .ch12_meeting_paper
  | "CM13" => some .ch13_personal_comm
  | "CM14" => some .ch14_preprint
  | "CM15" => some .ch15_audiovisual
  | "CM18" => some .ch18_electronic_disk
  | "CM22" => some .ch22_online_book
  | "CM22_chapter" => some .ch22_online_book_chapter
  | "CM23" => some .ch23_online_journal
  | "CM24_dataset" => some .ch24_dataset
  | "CM24_software" => some .ch24_software
  | "CM25" => some .ch25_website
  | "CM25_part" => some .ch25_website_part
  | "CM26_blog" => some .ch26_blog
  | "CM26_email" => some .ch26_email_list
  | _ => none

def basis : VancouverSection → VancouverBasis
  | .explicitlyUnsupported _ => .unsupported
  | _ => .citingMedicine

def isUnsupported : VancouverSection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isImplemented : VancouverSection → Bool
  | .explicitlyUnsupported _ => false
  | _ => true

def isRefused (s : VancouverSection) : Bool :=
  s.isUnsupported || !s.isImplemented

def isPersonalComm : VancouverSection → Bool
  | .ch13_personal_comm => true
  | _ => false

end VancouverSection

structure VancouverRecord where
  id : RecordId
  vancouverSection : VancouverSection
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  hasEtAl : Bool := false
  date : DateStatus := .noDate
  updatedDate : Option PartialDate := none
  accessedDate : Option PartialDate := none
  eventDate : Option PartialDate := none
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  translatedTitle : Option CleanText := none
  originalLanguage : Option CleanText := none
  containerTitle : Option ContainerTitle := none
  edition : Option CleanText := none
  series : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  partLabel : Option CleanText := none
  supplement : Option CleanText := none
  articleNumber : Option CleanText := none
  locator : Option Locator := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  institution : Option CleanText := none
  eventName : Option CleanText := none
  eventLocation : Option CleanText := none
  reportNumber : Option CleanText := none
  patentNumber : Option CleanText := none
  patentCountry : Option CleanText := none
  degreeType : Option CleanText := none
  medium : Option CleanText := none
  version : Option CleanText := none
  repository : Option CleanText := none
  legalCitation : Option CleanText := none
  sectionColumn : Option CleanText := none
  scale : Option CleanText := none
  extent : Option CleanText := none
  pmid : Option CleanText := none
  pmcid : Option CleanText := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  note : Option CleanText := none
  deriving DecidableEq, Repr

structure VancouverDocument where
  records : List VancouverRecord
  clusters : List CitationCluster
  deriving DecidableEq, Repr

namespace FormatNormalize

def normalizeOptionalFields (r : VancouverRecord) : VancouverRecord :=
  { r with
    translatedTitle := Core.FormatNormalize.optTrimNonBlank r.translatedTitle
    originalLanguage := Core.FormatNormalize.optTrimNonBlank r.originalLanguage
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    edition := Core.FormatNormalize.optTrimNonBlank r.edition
    series := Core.FormatNormalize.optTrimNonBlank r.series
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    partLabel := Core.FormatNormalize.optTrimNonBlank r.partLabel
    supplement := Core.FormatNormalize.optTrimNonBlank r.supplement
    articleNumber := Core.FormatNormalize.optTrimNonBlank r.articleNumber
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    publisherPlace := Core.FormatNormalize.optTrimNonBlank r.publisherPlace
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    eventName := Core.FormatNormalize.optTrimNonBlank r.eventName
    eventLocation := Core.FormatNormalize.optTrimNonBlank r.eventLocation
    reportNumber := Core.FormatNormalize.optTrimNonBlank r.reportNumber
    patentNumber := Core.FormatNormalize.optTrimNonBlank r.patentNumber
    patentCountry := Core.FormatNormalize.optTrimNonBlank r.patentCountry
    degreeType := Core.FormatNormalize.optTrimNonBlank r.degreeType
    medium := Core.FormatNormalize.optTrimNonBlank r.medium
    version := Core.FormatNormalize.optTrimNonBlank r.version
    repository := Core.FormatNormalize.optTrimNonBlank r.repository
    legalCitation := Core.FormatNormalize.optTrimNonBlank r.legalCitation
    sectionColumn := Core.FormatNormalize.optTrimNonBlank r.sectionColumn
    scale := Core.FormatNormalize.optTrimNonBlank r.scale
    extent := Core.FormatNormalize.optTrimNonBlank r.extent
    pmid := Core.FormatNormalize.optTrimNonBlank r.pmid
    pmcid := Core.FormatNormalize.optTrimNonBlank r.pmcid
    note := Core.FormatNormalize.optTrimNonBlank r.note }

def normalizeRecord (r : VancouverRecord) : VancouverRecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.Vancouver
