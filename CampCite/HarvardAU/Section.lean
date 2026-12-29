import CampCite.Core

namespace CampCite.HarvardAU

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive HarvardAUBasis where
  | unswOfficial
  | agps6
  | apaAdaptation
  | aglcAdaptation
  | unsupported
  deriving DecidableEq, Repr

def HarvardAUBasis.code : HarvardAUBasis → String
  | .unswOfficial => "unsw_official"
  | .agps6 => "agps6"
  | .apaAdaptation => "apa_adaptation"
  | .aglcAdaptation => "aglc_adaptation"
  | .unsupported => "unsupported"

inductive HarvardAUSection where
  | unsw_journal
  | unsw_book
  | unsw_book_chapter
  | unsw_report
  | unsw_thesis
  | unsw_newspaper
  | unsw_webpage
  | unsw_social_media
  | unsw_film
  | unsw_tv_program
  | unsw_tv_episode
  | unsw_online_video
  | unsw_podcast
  | unsw_conference_unpublished
  | unsw_ai_tool
  | unsw_ai_chat
  | agps6_conference_published
  | agps6_dataset
  | agps6_standard
  | agps6_other
  | apa_preprint
  | apa_software
  | apa_mobile_app
  | aglc_case
  | aglc_legislation
  | explicitlyUnsupported (sid : CleanText)
  deriving DecidableEq, Repr

namespace HarvardAUSection

def code : HarvardAUSection → String
  | .unsw_journal => "unsw_journal"
  | .unsw_book => "unsw_book"
  | .unsw_book_chapter => "unsw_book_chapter"
  | .unsw_report => "unsw_report"
  | .unsw_thesis => "unsw_thesis"
  | .unsw_newspaper => "unsw_newspaper"
  | .unsw_webpage => "unsw_webpage"
  | .unsw_social_media => "unsw_social_media"
  | .unsw_film => "unsw_film"
  | .unsw_tv_program => "unsw_tv_program"
  | .unsw_tv_episode => "unsw_tv_episode"
  | .unsw_online_video => "unsw_online_video"
  | .unsw_podcast => "unsw_podcast"
  | .unsw_conference_unpublished => "unsw_conference_unpublished"
  | .unsw_ai_tool => "unsw_ai_tool"
  | .unsw_ai_chat => "unsw_ai_chat"
  | .agps6_conference_published => "agps6_conference_published"
  | .agps6_dataset => "agps6_dataset"
  | .agps6_standard => "agps6_standard"
  | .agps6_other => "agps6_other"
  | .apa_preprint => "apa_preprint"
  | .apa_software => "apa_software"
  | .apa_mobile_app => "apa_mobile_app"
  | .aglc_case => "aglc_case"
  | .aglc_legislation => "aglc_legislation"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option HarvardAUSection
  | "unsw_journal" => some .unsw_journal
  | "unsw_book" => some .unsw_book
  | "unsw_book_chapter" => some .unsw_book_chapter
  | "unsw_report" => some .unsw_report
  | "unsw_thesis" => some .unsw_thesis
  | "unsw_newspaper" => some .unsw_newspaper
  | "unsw_webpage" => some .unsw_webpage
  | "unsw_social_media" => some .unsw_social_media
  | "unsw_film" => some .unsw_film
  | "unsw_tv_program" => some .unsw_tv_program
  | "unsw_tv_episode" => some .unsw_tv_episode
  | "unsw_online_video" => some .unsw_online_video
  | "unsw_podcast" => some .unsw_podcast
  | "unsw_conference_unpublished" => some .unsw_conference_unpublished
  | "unsw_ai_tool" => some .unsw_ai_tool
  | "unsw_ai_chat" => some .unsw_ai_chat
  | "agps6_conference_published" => some .agps6_conference_published
  | "agps6_dataset" => some .agps6_dataset
  | "agps6_standard" => some .agps6_standard
  | "agps6_other" => some .agps6_other
  | "apa_preprint" => some .apa_preprint
  | "apa_software" => some .apa_software
  | "apa_mobile_app" => some .apa_mobile_app
  | "aglc_case" => some .aglc_case
  | "aglc_legislation" => some .aglc_legislation
  | _ => none

def basis : HarvardAUSection → HarvardAUBasis
  | .unsw_journal | .unsw_book | .unsw_book_chapter | .unsw_report
  | .unsw_thesis | .unsw_newspaper | .unsw_webpage | .unsw_social_media
  | .unsw_film | .unsw_tv_program | .unsw_tv_episode | .unsw_online_video
  | .unsw_podcast | .unsw_conference_unpublished | .unsw_ai_tool | .unsw_ai_chat => .unswOfficial
  | .agps6_conference_published | .agps6_dataset | .agps6_standard | .agps6_other => .agps6
  | .apa_preprint | .apa_software | .apa_mobile_app => .apaAdaptation
  | .aglc_case | .aglc_legislation => .aglcAdaptation
  | .explicitlyUnsupported _ => .unsupported

def isUnsupported : HarvardAUSection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isImplemented : HarvardAUSection → Bool
  | .explicitlyUnsupported _ => false
  | _ => true

def isRefused (s : HarvardAUSection) : Bool :=
  s.isUnsupported || !s.isImplemented

def isLegal : HarvardAUSection → Bool
  | .aglc_case | .aglc_legislation => true
  | _ => false

def isAudiovisual : HarvardAUSection → Bool
  | .unsw_film | .unsw_tv_program | .unsw_tv_episode | .unsw_online_video | .unsw_podcast => true
  | _ => false

def isConference : HarvardAUSection → Bool
  | .unsw_conference_unpublished | .agps6_conference_published => true
  | _ => false

def isTitleLedAV : HarvardAUSection → Bool
  | .unsw_film | .unsw_tv_program | .unsw_tv_episode => true
  | _ => false

def isFilm : HarvardAUSection → Bool
  | .unsw_film => true
  | _ => false

def isItalicTitleInText : HarvardAUSection → Bool
  | .unsw_book | .unsw_report | .unsw_webpage | .unsw_film
  | .unsw_tv_program | .unsw_online_video | .unsw_podcast | .unsw_ai_tool
  | .agps6_dataset | .agps6_standard | .apa_software | .apa_mobile_app
  | .aglc_case | .aglc_legislation => true
  | _ => false

end HarvardAUSection

structure HarvardAURecord where
  id : RecordId
  harvardSection : HarvardAUSection
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  otherContributors : List Contributor := []
  hasEtAl : Bool := false
  date : DateStatus := .noDate
  conferenceDate : Option PartialDate := none
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  shortTitle : Option WorkTitle := none
  translatedTitle : Option CleanText := none
  containerTitle : Option ContainerTitle := none
  containerPreserveCase : Bool := false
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
  descriptors : List CleanText := []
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
  secondaryOnly : Bool := false
  deriving DecidableEq, Repr

structure HarvardAUDocument where
  records : List HarvardAURecord
  clusters : List CitationCluster
  deriving DecidableEq, Repr

namespace FormatNormalize

def normalizeOptionalFields (r : HarvardAURecord) : HarvardAURecord :=
  { r with
    translatedTitle := Core.FormatNormalize.optTrimNonBlank r.translatedTitle
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    edition := Core.FormatNormalize.optTrimNonBlank r.edition
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    supplement := Core.FormatNormalize.optTrimNonBlank r.supplement
    articleNumber := Core.FormatNormalize.optTrimNonBlank r.articleNumber
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    publisherPlace := Core.FormatNormalize.optTrimNonBlank r.publisherPlace
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    archive := Core.FormatNormalize.optTrimNonBlank r.archive
    archiveId := Core.FormatNormalize.optTrimNonBlank r.archiveId
    reportNumber := Core.FormatNormalize.optTrimNonBlank r.reportNumber
    version := Core.FormatNormalize.optTrimNonBlank r.version
    genre := Core.FormatNormalize.optTrimNonBlank r.genre
    descriptors := r.descriptors.filterMap (fun d => Core.FormatNormalize.optTrimNonBlank (some d))
    handle := Core.FormatNormalize.optTrimNonBlank r.handle
    partLabel := Core.FormatNormalize.optTrimNonBlank r.partLabel
    conferenceName := Core.FormatNormalize.optTrimNonBlank r.conferenceName
    conferenceLocation := Core.FormatNormalize.optTrimNonBlank r.conferenceLocation
    jurisdiction := Core.FormatNormalize.optTrimNonBlank r.jurisdiction
    legalCitation := Core.FormatNormalize.optTrimNonBlank r.legalCitation
    court := Core.FormatNormalize.optTrimNonBlank r.court
    arxivId := Core.FormatNormalize.optTrimNonBlank r.arxivId }

def normalizeRecord (r : HarvardAURecord) : HarvardAURecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor?
    otherContributors := r.otherContributors.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.HarvardAU
