import CampCite.Core
import CampCite.CTR13.SectionGroups
import CampCite.CTR13.SectionCode
import CampCite.CTR13.SectionParse

namespace CampCite.CTR13

open CampCite.Core

/-- Frozen Stage 2 CTR 13th record; omits `publisherPlace` by construction (dropped in CTR 13th). -/
structure CTRRecord where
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

structure CitationDocument where
  records : List CTRRecord
  clusters : List CitationCluster
  listAllAuthorsInRefs : Bool := true
  strictAccessedDate : Bool := false
  forceAccessedWithDoi : Bool := false
  deriving DecidableEq, Repr

end CampCite.CTR13
