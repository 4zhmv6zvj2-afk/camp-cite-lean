import CampCite.Core

namespace CampCite.Chicago18

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive ChicagoSystem where
  | notesBib
  | authorDate
  deriving DecidableEq, Repr

namespace ChicagoSystem

def code : ChicagoSystem → String
  | .notesBib => "chicago_nb"
  | .authorDate => "chicago_ad"

def parse : String → Option ChicagoSystem
  | "chicago_nb" => some .notesBib
  | "chicago_ad" => some .authorDate
  | _ => none

end ChicagoSystem

inductive ChicagoBasis where
  | cmos18Ch13
  | cmos18Ch14
  | cmos18QuickGuide
  | unsupported
  deriving DecidableEq, Repr

namespace ChicagoBasis

def code : ChicagoBasis → String
  | .cmos18Ch13 => "cmos18_ch13"
  | .cmos18Ch14 => "cmos18_ch14"
  | .cmos18QuickGuide => "cmos18_quick_guide"
  | .unsupported => "unsupported"

end ChicagoBasis

inductive Chicago18Section where
  | ch14_book
  | ch14_ebook
  | ch14_edited_book
  | ch14_book_chapter
  | ch14_translated_book
  | ch14_multivolume
  | ch14_journal
  | ch14_magazine
  | ch14_newspaper
  | ch14_book_review
  | ch14_website
  | ch14_blog
  | ch14_social
  | ch14_personal_comm
  | ch14_generative_ai
  | ch14_thesis
  | ch14_conference_paper
  | ch14_report
  | ch14_audiovisual
  | ch14_dataset_software
  | ch14_encyclopedia
  | ch14_legal_case
  | ch14_statute
  | ch14_secondary
  | explicitlyUnsupported (sectionId : CleanText)
  deriving DecidableEq, Repr

namespace Chicago18Section

def code : Chicago18Section → String
  | .ch14_book => "ch14_book"
  | .ch14_ebook => "ch14_ebook"
  | .ch14_edited_book => "ch14_edited_book"
  | .ch14_book_chapter => "ch14_book_chapter"
  | .ch14_translated_book => "ch14_translated_book"
  | .ch14_multivolume => "ch14_multivolume"
  | .ch14_journal => "ch14_journal"
  | .ch14_magazine => "ch14_magazine"
  | .ch14_newspaper => "ch14_newspaper"
  | .ch14_book_review => "ch14_book_review"
  | .ch14_website => "ch14_website"
  | .ch14_blog => "ch14_blog"
  | .ch14_social => "ch14_social"
  | .ch14_personal_comm => "ch14_personal_comm"
  | .ch14_generative_ai => "ch14_generative_ai"
  | .ch14_thesis => "ch14_thesis"
  | .ch14_conference_paper => "ch14_conference_paper"
  | .ch14_report => "ch14_report"
  | .ch14_audiovisual => "ch14_audiovisual"
  | .ch14_dataset_software => "ch14_dataset_software"
  | .ch14_encyclopedia => "ch14_encyclopedia"
  | .ch14_legal_case => "ch14_legal_case"
  | .ch14_statute => "ch14_statute"
  | .ch14_secondary => "ch14_secondary"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option Chicago18Section
  | "ch14_book" => some .ch14_book
  | "ch14_ebook" => some .ch14_ebook
  | "ch14_edited_book" => some .ch14_edited_book
  | "ch14_book_chapter" => some .ch14_book_chapter
  | "ch14_translated_book" => some .ch14_translated_book
  | "ch14_multivolume" => some .ch14_multivolume
  | "ch14_journal" => some .ch14_journal
  | "ch14_magazine" => some .ch14_magazine
  | "ch14_newspaper" => some .ch14_newspaper
  | "ch14_book_review" => some .ch14_book_review
  | "ch14_website" => some .ch14_website
  | "ch14_blog" => some .ch14_blog
  | "ch14_social" => some .ch14_social
  | "ch14_personal_comm" => some .ch14_personal_comm
  | "ch14_generative_ai" => some .ch14_generative_ai
  | "ch14_thesis" => some .ch14_thesis
  | "ch14_conference_paper" => some .ch14_conference_paper
  | "ch14_report" => some .ch14_report
  | "ch14_audiovisual" => some .ch14_audiovisual
  | "ch14_dataset_software" => some .ch14_dataset_software
  | "ch14_encyclopedia" => some .ch14_encyclopedia
  | "ch14_legal_case" => some .ch14_legal_case
  | "ch14_statute" => some .ch14_statute
  | "ch14_secondary" => some .ch14_secondary
  | _ => none

def basis : Chicago18Section → ChicagoBasis
  | .explicitlyUnsupported _ => .unsupported
  | _ => .cmos18Ch14

def isUnsupported : Chicago18Section → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isImplemented : Chicago18Section → Bool
  | .explicitlyUnsupported _ => false
  | _ => true

def isRefused (s : Chicago18Section) : Bool :=
  s.isUnsupported || !s.isImplemented

def isLegal : Chicago18Section → Bool
  | .ch14_legal_case | .ch14_statute => true
  | _ => false

/-- CMOS 18th §14.111 (personal comm) and §14.112 (unshared generative AI): note/text only. -/
def isNoteOrTextOnly (s : Chicago18Section) (hasShareableUrl : Bool := false) : Bool :=
  match s with
  | .ch14_personal_comm => true
  | .ch14_generative_ai => !hasShareableUrl
  | _ => false

end Chicago18Section

structure Chicago18Record where
  id : RecordId
  chicagoSection : Chicago18Section
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  hasEtAl : Bool := false
  date : DateStatus := .noDate
  originalDate : Option PartialDate := none
  accessedDate : Option PartialDate := none
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  shortTitle : Option WorkTitle := none
  containerTitle : Option ContainerTitle := none
  reviewedWorkTitle : Option WorkTitle := none
  reviewedAuthor : List Contributor := []
  edition : Option CleanText := none
  series : Option CleanText := none
  volume : Option CleanText := none
  totalVolumes : Option CleanText := none
  issue : Option CleanText := none
  chapterNumber : Option CleanText := none
  locator : Option Locator := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  institution : Option CleanText := none
  conferenceName : Option CleanText := none
  conferenceLocation : Option CleanText := none
  conferenceDate : Option PartialDate := none
  reportNumber : Option CleanText := none
  version : Option CleanText := none
  genre : Option CleanText := none
  medium : Option CleanText := none
  handle : Option CleanText := none
  platform : Option CleanText := none
  legalCitation : Option CleanText := none
  court : Option CleanText := none
  jurisdiction : Option CleanText := none
  originalSource : Option CleanText := none
  note : Option CleanText := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  deriving DecidableEq, Repr

namespace Chicago18Record

def hasShareableLink (r : Chicago18Record) : Bool :=
  r.url.isSome || r.doi.isSome

def isNoteOrTextOnly (r : Chicago18Record) : Bool :=
  r.chicagoSection.isNoteOrTextOnly r.hasShareableLink

end Chicago18Record

structure Chicago18Document where
  system : ChicagoSystem := .notesBib
  records : List Chicago18Record
  clusters : List CitationCluster
  deriving DecidableEq, Repr

namespace FormatNormalize

def normalizeOptionalFields (r : Chicago18Record) : Chicago18Record :=
  { r with
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    edition := Core.FormatNormalize.optTrimNonBlank r.edition
    series := Core.FormatNormalize.optTrimNonBlank r.series
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    totalVolumes := Core.FormatNormalize.optTrimNonBlank r.totalVolumes
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    chapterNumber := Core.FormatNormalize.optTrimNonBlank r.chapterNumber
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    publisherPlace := Core.FormatNormalize.optTrimNonBlank r.publisherPlace
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    conferenceName := Core.FormatNormalize.optTrimNonBlank r.conferenceName
    conferenceLocation := Core.FormatNormalize.optTrimNonBlank r.conferenceLocation
    reportNumber := Core.FormatNormalize.optTrimNonBlank r.reportNumber
    version := Core.FormatNormalize.optTrimNonBlank r.version
    genre := Core.FormatNormalize.optTrimNonBlank r.genre
    medium := Core.FormatNormalize.optTrimNonBlank r.medium
    handle := Core.FormatNormalize.optTrimNonBlank r.handle
    platform := Core.FormatNormalize.optTrimNonBlank r.platform
    legalCitation := Core.FormatNormalize.optTrimNonBlank r.legalCitation
    court := Core.FormatNormalize.optTrimNonBlank r.court
    jurisdiction := Core.FormatNormalize.optTrimNonBlank r.jurisdiction
    originalSource := Core.FormatNormalize.optTrimNonBlank r.originalSource
    note := Core.FormatNormalize.optTrimNonBlank r.note }

def normalizeRecord (r : Chicago18Record) : Chicago18Record :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor?
    reviewedAuthor := r.reviewedAuthor.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.Chicago18
