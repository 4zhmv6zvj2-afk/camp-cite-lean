import CampCite.Core

namespace CampCite.MLA9

open CampCite.Core

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

inductive MLABasis where
  | mlaOfficial
  | mlaStyleCenterAI
  | unsupported
  deriving DecidableEq, Repr

def MLABasis.code : MLABasis → String
  | .mlaOfficial => "mla_official"
  | .mlaStyleCenterAI => "mla_style_center_ai"
  | .unsupported => "unsupported"

inductive MLASection where
  | ch05_2_template
  | ch05_100_book
  | ch05_100_chapter
  | ch05_100_journal
  | ch05_100_magazine
  | ch05_100_newspaper
  | ch05_100_webpage
  | ch05_100_film_tv
  | ch05_100_audio_video
  | ch05_100_social
  | ch05_100_thesis
  | ch05_100_gov_legal
  | ch05_100_interview_comm
  | mla_ai
  | explicitlyUnsupported (sectionId : CleanText)
  deriving DecidableEq, Repr

namespace MLASection

def code : MLASection → String
  | .ch05_2_template => "5.2_template"
  | .ch05_100_book => "5.100_book"
  | .ch05_100_chapter => "5.100_chapter"
  | .ch05_100_journal => "5.100_journal"
  | .ch05_100_magazine => "5.100_magazine"
  | .ch05_100_newspaper => "5.100_newspaper"
  | .ch05_100_webpage => "5.100_webpage"
  | .ch05_100_film_tv => "5.100_film_tv"
  | .ch05_100_audio_video => "5.100_audio_video"
  | .ch05_100_social => "5.100_social"
  | .ch05_100_thesis => "5.100_thesis"
  | .ch05_100_gov_legal => "5.100_gov_legal"
  | .ch05_100_interview_comm => "5.100_interview_comm"
  | .mla_ai => "mla_ai"
  | .explicitlyUnsupported sectionId => sectionId.val

def parse : String → Option MLASection
  | "5.2_template" => some .ch05_2_template
  | "5.100_book" => some .ch05_100_book
  | "5.100_chapter" => some .ch05_100_chapter
  | "5.100_journal" => some .ch05_100_journal
  | "5.100_magazine" => some .ch05_100_magazine
  | "5.100_newspaper" => some .ch05_100_newspaper
  | "5.100_webpage" => some .ch05_100_webpage
  | "5.100_film_tv" => some .ch05_100_film_tv
  | "5.100_audio_video" => some .ch05_100_audio_video
  | "5.100_social" => some .ch05_100_social
  | "5.100_thesis" => some .ch05_100_thesis
  | "5.100_gov_legal" => some .ch05_100_gov_legal
  | "5.100_interview_comm" => some .ch05_100_interview_comm
  | "mla_ai" => some .mla_ai
  | _ => none

def basis : MLASection → MLABasis
  | .mla_ai => .mlaStyleCenterAI
  | .explicitlyUnsupported _ => .unsupported
  | _ => .mlaOfficial

def isUnsupported : MLASection → Bool
  | .explicitlyUnsupported _ => true
  | _ => false

def isPeriodical : MLASection → Bool
  | .ch05_100_journal | .ch05_100_magazine | .ch05_100_newspaper => true
  | _ => false

def isOnlineDefault : MLASection → Bool
  | .ch05_100_webpage | .ch05_100_social | .mla_ai => true
  | _ => false

def isPartOfContainerDefault : MLASection → Bool
  | .ch05_100_chapter | .ch05_100_journal | .ch05_100_magazine
  | .ch05_100_newspaper | .ch05_100_social | .mla_ai => true
  | _ => false

end MLASection

/-- Unified MLA 9th container (Elements 3-9, §§5.31-5.37). -/
structure MLAContainer where
  title : Option ContainerTitle := none
  titlePreserveCase : Bool := false
  contributors : List Contributor := []
  version : Option CleanText := none
  number : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  publisher : Option CleanText := none
  date : DateStatus := .noDate
  location : Option CleanText := none
  locator : Option Locator := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  accessedDate : Option PartialDate := none
  deriving DecidableEq, Repr

structure MLARecord where
  id : RecordId
  mlaSection : MLASection
  creators : List Contributor := []
  editors : List Contributor := []
  translators : List Contributor := []
  otherContributors : List Contributor := []
  hasEtAl : Bool := false
  title : WorkTitle := { tokens := [] }
  titlePreserveCase : Bool := false
  shortTitle : Option WorkTitle := none
  isTitleDescription : Bool := false
  isStandalone : Option Bool := none
  containerTitle : Option ContainerTitle := none
  containerPreserveCase : Bool := false
  version : Option CleanText := none
  number : Option CleanText := none
  volume : Option CleanText := none
  issue : Option CleanText := none
  publisher : Option CleanText := none
  publisherPlace : Option CleanText := none
  date : DateStatus := .noDate
  originalDate : Option PartialDate := none
  location : Option CleanText := none
  locator : Option Locator := none
  doi : Option NormalizedUrl := none
  url : Option NormalizedUrl := none
  accessedDate : Option PartialDate := none
  genre : Option CleanText := none
  institution : Option CleanText := none
  handle : Option CleanText := none
  secondContainer : Option MLAContainer := none
  inTextOnly : Bool := false
  secondaryOnly : Bool := false
  deriving DecidableEq, Repr

structure MLADocument where
  records : List MLARecord
  clusters : List CitationCluster
  deriving DecidableEq, Repr

def hasOnlinePresence (r : MLARecord) : Bool :=
  r.mlaSection.isOnlineDefault ||
  r.doi.isSome || r.url.isSome ||
  (match r.secondContainer with
   | some c2 => c2.doi.isSome || c2.url.isSome
   | none => false)

def isStandaloneWork (r : MLARecord) : Bool :=
  match r.isStandalone with
  | some b => b
  | none =>
    if r.isTitleDescription then false
    else if r.mlaSection.isPartOfContainerDefault then false
    else match r.mlaSection with
      | .ch05_100_book => true
      | .ch05_100_thesis =>
        r.containerTitle.isSome || r.publisher.isSome || r.doi.isSome ||
        r.url.isSome || r.secondContainer.isSome
      | .ch05_100_interview_comm => false
      | _ => Core.FormatNormalize.isMissingContainer r.containerTitle

namespace FormatNormalize

def normalizeContainer (c : MLAContainer) : MLAContainer :=
  { c with
    title := Core.FormatNormalize.optTrimContainer c.title
    contributors := c.contributors.filterMap Core.FormatNormalize.normalizeContributor?
    version := Core.FormatNormalize.optTrimNonBlank c.version
    number := Core.FormatNormalize.optTrimNonBlank c.number
    volume := Core.FormatNormalize.optTrimNonBlank c.volume
    issue := Core.FormatNormalize.optTrimNonBlank c.issue
    publisher := Core.FormatNormalize.optTrimNonBlank c.publisher
    location := Core.FormatNormalize.optTrimNonBlank c.location }

def normalizeOptionalFields (r : MLARecord) : MLARecord :=
  { r with
    containerTitle := Core.FormatNormalize.optTrimContainer r.containerTitle
    version := Core.FormatNormalize.optTrimNonBlank r.version
    number := Core.FormatNormalize.optTrimNonBlank r.number
    volume := Core.FormatNormalize.optTrimNonBlank r.volume
    issue := Core.FormatNormalize.optTrimNonBlank r.issue
    publisher := Core.FormatNormalize.optTrimNonBlank r.publisher
    publisherPlace := Core.FormatNormalize.optTrimNonBlank r.publisherPlace
    location := Core.FormatNormalize.optTrimNonBlank r.location
    genre := Core.FormatNormalize.optTrimNonBlank r.genre
    institution := Core.FormatNormalize.optTrimNonBlank r.institution
    handle := Core.FormatNormalize.optTrimNonBlank r.handle
    secondContainer := r.secondContainer.map normalizeContainer }

def normalizeRecord (r : MLARecord) : MLARecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    editors := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
    translators := r.translators.filterMap Core.FormatNormalize.normalizeContributor?
    otherContributors := r.otherContributors.filterMap Core.FormatNormalize.normalizeContributor? }

end FormatNormalize

end CampCite.MLA9
