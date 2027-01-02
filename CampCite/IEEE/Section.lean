import CampCite.Core

namespace CampCite.IEEE

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive IEEEBasis where
  | ieeeOfficial
  | unsupported
  deriving DecidableEq, Repr

def IEEEBasis.code : IEEEBasis → String
  | .ieeeOfficial => "ieee_official"
  | .unsupported => "unsupported"

inductive IEEEPubStatus where
  | earlyAccess
  | toBePublished
  | submittedForPublication
  | unpublished
  deriving DecidableEq, Repr

namespace IEEEPubStatus

def code : IEEEPubStatus → String
  | .earlyAccess => "early_access"
  | .toBePublished => "to_be_published"
  | .submittedForPublication => "submitted_for_publication"
  | .unpublished => "unpublished"

def parse : String → Option IEEEPubStatus
  | "early_access" => some .earlyAccess
  | "to_be_published" => some .toBePublished
  | "submitted_for_publication" => some .submittedForPublication
  | "unpublished" => some .unpublished
  | _ => none

end IEEEPubStatus

inductive IEEESection where
  | secII_A_blog
  | secII_B_book
  | secII_B_book_chapter
  | secII_C_presented
  | secII_C_proceedings
  | secII_C_online_paper
  | secII_D_course
  | secII_D_coursepack
  | secII_E_dataset
  | secII_F_handbook
  | secII_G_lecture_notes
  | secII_G_lecture_online
  | secII_H_case
  | secII_H_law
  | secII_I_manual_print
  | secII_I_manual_online
  | secII_J_news
  | secII_K_online_video
  | secII_L_patent
  | secII_L_patent_online
  | secII_M_periodical
  | secII_M_virtual_journal
  | secII_N_report
  | secII_O_software
  | secII_P_standard
  | secII_Q_thesis
  | secII_R_us_government
  | secII_S_private_comm
  | secII_S_unpublished
  | secII_S_preprint_arxiv
  | secII_T_website
  | secII_T_social_media
  | explicitlyUnsupported (sid : CleanText)
  deriving DecidableEq, Repr

namespace IEEESection

def code : IEEESection → String
  | .secII_A_blog => "II.A"
  | .secII_B_book => "II.B"
  | .secII_B_book_chapter => "II.B_chapter"
  | .secII_C_presented => "II.C_presented"
  | .secII_C_proceedings => "II.C_proceedings"
  | .secII_C_online_paper => "II.C_online_paper"
  | .secII_D_course => "II.D"
  | .secII_D_coursepack => "II.D_coursepack"
  | .secII_E_dataset => "II.E"
  | .secII_F_handbook => "II.F"
  | .secII_G_lecture_notes => "II.G_notes"
  | .secII_G_lecture_online => "II.G_online"
  | .secII_H_case => "II.H_case"
  | .secII_H_law => "II.H_law"
  | .secII_I_manual_print => "II.I_print"
  | .secII_I_manual_online => "II.I_online"
  | .secII_J_news => "II.J"
  | .secII_K_online_video => "II.K"
  | .secII_L_patent => "II.L"
  | .secII_L_patent_online => "II.L_online"
  | .secII_M_periodical => "II.M"
  | .secII_M_virtual_journal => "II.M_virtual_journal"
  | .secII_N_report => "II.N"
  | .secII_O_software => "II.O"
  | .secII_P_standard => "II.P"
  | .secII_Q_thesis => "II.Q"
  | .secII_R_us_government => "II.R"
  | .secII_S_private_comm => "II.S_private_comm"
  | .secII_S_unpublished => "II.S_unpublished"
  | .secII_S_preprint_arxiv => "II.S_arxiv"
  | .secII_T_website => "II.T"
  | .secII_T_social_media => "II.T_social"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option IEEESection
  | "II.A" => some .secII_A_blog
  | "II.B" => some .secII_B_book
  | "II.B_chapter" => some .secII_B_book_chapter
  | "II.C_presented" => some .secII_C_presented
  | "II.C_proceedings" => some .secII_C_proceedings
  | "II.C_online_paper" => some .secII_C_online_paper
  | "II.D" => some .secII_D_course
  | "II.D_coursepack" => some .secII_D_coursepack
  | "II.E" => some .secII_E_dataset
  | "II.F" => some .secII_F_handbook
  | "II.G_notes" => some .secII_G_lecture_notes
  | "II.G_online" => some .secII_G_lecture_online
  | "II.H_case" => some .secII_H_case
  | "II.H_law" => some .secII_H_law
  | "II.I_print" => some .secII_I_manual_print
  | "II.I_online" => some .secII_I_manual_online
  | "II.J" => some .secII_J_news
  | "II.K" => some .secII_K_online_video
  | "II.L" => some .secII_L_patent
  | "II.L_online" => some .secII_L_patent_online
  | "II.M" => some .secII_M_periodical
  | "II.M_virtual_journal" => some .secII_M_virtual_journal
  | "II.N" => some .secII_N_report
  | "II.O" => some .secII_O_software
  | "II.P" => some .secII_P_standard
  | "II.Q" => some .secII_Q_thesis
  | "II.R" => some .secII_R_us_government
  | "II.S_private_comm" => some .secII_S_private_comm
  | "II.S_unpublished" => some .secII_S_unpublished
  | "II.S_arxiv" => some .secII_S_preprint_arxiv
  | "II.T" => some .secII_T_website
  | "II.T_social" => some .secII_T_social_media
  | _ => none

def basis : IEEESection → IEEEBasis
  | .explicitlyUnsupported _ => .unsupported
  | _ => .ieeeOfficial

def isUnsupported : IEEESection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isImplemented : IEEESection → Bool
  | .secII_A_blog
  | .secII_B_book | .secII_B_book_chapter
  | .secII_C_presented | .secII_C_proceedings | .secII_C_online_paper
  | .secII_D_course | .secII_D_coursepack
  | .secII_E_dataset
  | .secII_F_handbook
  | .secII_G_lecture_notes | .secII_G_lecture_online
  | .secII_H_case | .secII_H_law
  | .secII_I_manual_print | .secII_I_manual_online
  | .secII_J_news
  | .secII_K_online_video
  | .secII_L_patent | .secII_L_patent_online
  | .secII_M_periodical => true
  | _ => false

def isRefused (s : IEEESection) : Bool :=
  s.isUnsupported || !s.isImplemented

end IEEESection

structure IEEERecord where
  id : RecordId
  ieeeSection : IEEESection
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  hasEtAl : Bool := false
  date : DateStatus := .noDate
  conferenceDate : Option PartialDate := none
  accessedDate : Option PartialDate := none
  pubStatus : Option IEEEPubStatus := none
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  shortTitle : Option WorkTitle := none
  translatedTitle : Option CleanText := none
  originalLanguage : Option CleanText := none
  containerTitle : Option ContainerTitle := none
  edition : Option CleanText := none
  series : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  partLabel : Option CleanText := none
  chapterNumber : Option CleanText := none
  sectionNumber : Option CleanText := none
  articleNumber : Option CleanText := none
  locator : Option Locator := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  institution : Option CleanText := none
  department : Option CleanText := none
  conferenceName : Option CleanText := none
  conferenceLocation : Option CleanText := none
  reportNumber : Option CleanText := none
  paperNumber : Option CleanText := none
  patentNumber : Option CleanText := none
  standardNumber : Option CleanText := none
  version : Option CleanText := none
  repository : Option CleanText := none
  medium : Option CleanText := none
  genre : Option CleanText := none
  courseCode : Option CleanText := none
  semester : Option CleanText := none
  arxivId : Option CleanText := none
  legalCitation : Option CleanText := none
  court : Option CleanText := none
  jurisdiction : Option CleanText := none
  note : Option CleanText := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  useDoiUrl : Bool := false
  deriving DecidableEq, Repr

structure IEEEDocument where
  records : List IEEERecord
  clusters : List CitationCluster
  deriving DecidableEq, Repr

namespace FormatNormalize

def normalizeOptionalFields (r : IEEERecord) : IEEERecord :=
  { r with
    translatedTitle := Core.FormatNormalize.optTrimNonBlank r.translatedTitle
    originalLanguage := Core.FormatNormalize.optTrimNonBlank r.originalLanguage
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    edition := Core.FormatNormalize.optTrimNonBlank r.edition
    series := Core.FormatNormalize.optTrimNonBlank r.series
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    partLabel := Core.FormatNormalize.optTrimNonBlank r.partLabel
    chapterNumber := Core.FormatNormalize.optTrimNonBlank r.chapterNumber
    sectionNumber := Core.FormatNormalize.optTrimNonBlank r.sectionNumber
    articleNumber := Core.FormatNormalize.optTrimNonBlank r.articleNumber
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    publisherPlace := Core.FormatNormalize.optTrimNonBlank r.publisherPlace
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    department := Core.FormatNormalize.optTrimNonBlank r.department
    conferenceName := Core.FormatNormalize.optTrimNonBlank r.conferenceName
    conferenceLocation := Core.FormatNormalize.optTrimNonBlank r.conferenceLocation
    reportNumber := Core.FormatNormalize.optTrimNonBlank r.reportNumber
    paperNumber := Core.FormatNormalize.optTrimNonBlank r.paperNumber
    patentNumber := Core.FormatNormalize.optTrimNonBlank r.patentNumber
    standardNumber := Core.FormatNormalize.optTrimNonBlank r.standardNumber
    version := Core.FormatNormalize.optTrimNonBlank r.version
    repository := Core.FormatNormalize.optTrimNonBlank r.repository
    medium := Core.FormatNormalize.optTrimNonBlank r.medium
    genre := Core.FormatNormalize.optTrimNonBlank r.genre
    courseCode := Core.FormatNormalize.optTrimNonBlank r.courseCode
    semester := Core.FormatNormalize.optTrimNonBlank r.semester
    arxivId := Core.FormatNormalize.optTrimNonBlank r.arxivId
    legalCitation := Core.FormatNormalize.optTrimNonBlank r.legalCitation
    court := Core.FormatNormalize.optTrimNonBlank r.court
    jurisdiction := Core.FormatNormalize.optTrimNonBlank r.jurisdiction
    note := Core.FormatNormalize.optTrimNonBlank r.note }

def normalizeRecord (r : IEEERecord) : IEEERecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.IEEE
