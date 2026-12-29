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

inductive USLegalKind where
  | case
  | constitution
  | regulation
  | statute
  deriving DecidableEq, Repr

def containsSublist : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle => listHasPrefix (h :: t) needle || containsSublist t needle

private def hasNeedleFolded (haystack : List Char) (needle : String) : Bool :=
  containsSublist (foldSortChars haystack) needle.toList

private def startsWithFolded (haystack : List Char) (needle : String) : Bool :=
  listHasPrefix (foldSortChars haystack) needle.toList

/-- Classifies a G15 US legal record into Bluebook case, constitution, regulation, or statute. -/
def CTRRecord.classifyUSLegal (r : CTRRecord) : USLegalKind :=
  let tagChars := match r.formatTag, r.medium with
    | some t, _ => if CleanText.isBlank t then (r.medium.map CleanText.chars).getD [] else t.chars
    | none, some m => m.chars
    | none, none => []
  if !tagChars.isEmpty then
    if hasNeedleFolded tagChars "const" then .constitution
    else if hasNeedleFolded tagChars "reg" || hasNeedleFolded tagChars "cfr" ||
            hasNeedleFolded tagChars "c.f.r." then .regulation
    else if hasNeedleFolded tagChars "case" then .case
    else .statute
  else
    let tChars := r.title.renderSentenceCase.chars
    let idChars := (r.identifier.map CleanText.chars).getD []
    if hasNeedleFolded tChars "const." || hasNeedleFolded tChars "constitution" ||
       hasNeedleFolded idChars "const." || hasNeedleFolded idChars "constitution" then
      .constitution
    else if hasNeedleFolded tChars " v. " || hasNeedleFolded tChars " v " ||
            startsWithFolded tChars "in re " || startsWithFolded tChars "ex parte " ||
            startsWithFolded tChars "matter of " then
      .case
    else if hasNeedleFolded idChars "c.f.r." || hasNeedleFolded idChars "fed. reg." ||
            hasNeedleFolded tChars "c.f.r." then
      .regulation
    else
      .statute

end CampCite.CTR13
