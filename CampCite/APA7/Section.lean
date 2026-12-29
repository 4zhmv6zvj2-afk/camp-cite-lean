import CampCite.Core

namespace CampCite.APA7

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive APASection where
  | ch10_1_journal
  | ch10_1_magazine
  | ch10_1_newspaper
  | ch10_1_blog
  | ch10_2_book
  | ch10_2_reference_work
  | ch10_3_chapter
  | ch10_4_report
  | ch10_4_standard
  | ch10_4_press_release
  | ch10_5_proceedings
  | ch10_5_presentation
  | ch10_6_published
  | ch10_6_unpublished
  | ch10_7_review
  | ch10_8_preprint
  | ch10_8_manuscript
  | ch10_9_dataset
  | ch10_10_software
  | ch10_10_app
  | ch10_10_ai_chat
  | ch10_10_ai_tool
  | ch10_12_film
  | ch10_12_tv_episode
  | ch10_13_music
  | ch10_13_podcast
  | ch10_13_podcast_episode
  | ch10_14_video
  | ch10_15_social
  | ch10_16_webpage
  | ch09_other
  | ch11_4_case
  | ch11_5_legislation
  | ch10_11_test_scale
  | ch11_6_constitutions
  | ch11_7_admin_reg
  | ch11_8_leg_history
  | explicitlyUnsupported (sid : CleanText)
  deriving DecidableEq, Repr

namespace APASection

def code : APASection → String
  | .ch10_1_journal => "10.1"
  | .ch10_1_magazine => "10.1_magazine"
  | .ch10_1_newspaper => "10.1_newspaper"
  | .ch10_1_blog => "10.1_blog"
  | .ch10_2_book => "10.2"
  | .ch10_2_reference_work => "10.2_reference_work"
  | .ch10_3_chapter => "10.3"
  | .ch10_4_report => "10.4"
  | .ch10_4_standard => "10.4_standard"
  | .ch10_4_press_release => "10.4_press_release"
  | .ch10_5_proceedings => "10.5_proceedings"
  | .ch10_5_presentation => "10.5_presentation"
  | .ch10_6_published => "10.6_published"
  | .ch10_6_unpublished => "10.6_unpublished"
  | .ch10_7_review => "10.7"
  | .ch10_8_preprint => "10.8_preprint"
  | .ch10_8_manuscript => "10.8_manuscript"
  | .ch10_9_dataset => "10.9"
  | .ch10_10_software => "10.10_software"
  | .ch10_10_app => "10.10_app"
  | .ch10_10_ai_chat => "10.10_ai_chat"
  | .ch10_10_ai_tool => "10.10_ai_tool"
  | .ch10_12_film => "10.12_film"
  | .ch10_12_tv_episode => "10.12_tv_episode"
  | .ch10_13_music => "10.13_music"
  | .ch10_13_podcast => "10.13_podcast"
  | .ch10_13_podcast_episode => "10.13_podcast_episode"
  | .ch10_14_video => "10.14_video"
  | .ch10_15_social => "10.15"
  | .ch10_16_webpage => "10.16"
  | .ch09_other => "other"
  | .ch11_4_case => "11.4"
  | .ch11_5_legislation => "11.5"
  | .ch10_11_test_scale => "10.11_test"
  | .ch11_6_constitutions => "11.6"
  | .ch11_7_admin_reg => "11.7"
  | .ch11_8_leg_history => "11.8"
  | .explicitlyUnsupported sid => sid.val

def parse : String → Option APASection
  | "10.1" => some .ch10_1_journal
  | "10.1_magazine" => some .ch10_1_magazine
  | "10.1_newspaper" => some .ch10_1_newspaper
  | "10.1_blog" => some .ch10_1_blog
  | "10.2" => some .ch10_2_book
  | "10.2_reference_work" => some .ch10_2_reference_work
  | "10.3" => some .ch10_3_chapter
  | "10.4" => some .ch10_4_report
  | "10.4_standard" => some .ch10_4_standard
  | "10.4_press_release" => some .ch10_4_press_release
  | "10.5_proceedings" => some .ch10_5_proceedings
  | "10.5_presentation" => some .ch10_5_presentation
  | "10.6_published" => some .ch10_6_published
  | "10.6_unpublished" => some .ch10_6_unpublished
  | "10.7" => some .ch10_7_review
  | "10.8_preprint" => some .ch10_8_preprint
  | "10.8_manuscript" => some .ch10_8_manuscript
  | "10.9" => some .ch10_9_dataset
  | "10.10_software" => some .ch10_10_software
  | "10.10_app" => some .ch10_10_app
  | "10.10_ai_chat" => some .ch10_10_ai_chat
  | "10.10_ai_tool" => some .ch10_10_ai_tool
  | "10.12_film" => some .ch10_12_film
  | "10.12_tv_episode" => some .ch10_12_tv_episode
  | "10.13_music" => some .ch10_13_music
  | "10.13_podcast" => some .ch10_13_podcast
  | "10.13_podcast_episode" => some .ch10_13_podcast_episode
  | "10.14_video" => some .ch10_14_video
  | "10.15" => some .ch10_15_social
  | "10.16" => some .ch10_16_webpage
  | "other" => some .ch09_other
  | "11.4" => some .ch11_4_case
  | "11.5" => some .ch11_5_legislation
  | "10.11_test" => some .ch10_11_test_scale
  | "11.6" => some .ch11_6_constitutions
  | "11.7" => some .ch11_7_admin_reg
  | "11.8" => some .ch11_8_leg_history
  | _ => none

def isUnsupported : APASection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isLegal : APASection → Bool
  | .ch11_4_case | .ch11_5_legislation
  | .ch11_6_constitutions | .ch11_7_admin_reg | .ch11_8_leg_history => true
  | _ => false

def isAudiovisual : APASection → Bool
  | .ch10_12_film | .ch10_12_tv_episode | .ch10_13_music | .ch10_13_podcast
  | .ch10_13_podcast_episode | .ch10_14_video => true
  | _ => false

def isStandaloneWork : APASection → Bool
  | .ch10_1_journal | .ch10_1_magazine | .ch10_1_newspaper | .ch10_1_blog
  | .ch10_3_chapter | .ch10_5_proceedings | .ch10_7_review
  | .ch10_12_tv_episode | .ch10_13_podcast_episode
  | .ch11_4_case | .ch11_5_legislation
  | .ch11_6_constitutions | .ch11_7_admin_reg | .ch11_8_leg_history => false
  | _ => true

def usesFullDate : APASection → Bool
  | .ch10_1_magazine | .ch10_1_newspaper | .ch10_1_blog
  | .ch10_2_reference_work
  | .ch10_4_press_release | .ch10_5_presentation | .ch10_7_review
  | .ch10_10_ai_chat | .ch10_12_film | .ch10_12_tv_episode
  | .ch10_13_podcast | .ch10_13_podcast_episode | .ch10_14_video
  | .ch10_15_social | .ch10_16_webpage | .ch09_other => true
  | _ => false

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
  isOngoing : Bool := false
  inTextOnly : Bool := false
  secondaryOnly : Bool := false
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
    descriptors := r.descriptors.filterMap (fun d => Core.FormatNormalize.optTrimNonBlank (some d))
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
