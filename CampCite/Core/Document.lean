import CampCite.Core.CleanText
import CampCite.Core.Locator

namespace CampCite.Core

abbrev RecordId := CleanText

inductive ClusterMode where
  | parenthetical
  | narrative
  | quote
  deriving DecidableEq, Repr

structure CitationItem where
  recordId : RecordId
  prefixText : Option CleanText := none
  suffixText : Option CleanText := none
  locator : Option Locator := none
  primaryLocator : Option Locator := none
  suppressAuthor : Bool := false
  suppressDate : Bool := false
  secondaryOf : Option RecordId := none
  deriving DecidableEq, Repr

structure CitationCluster where
  id : CleanText
  mode : ClusterMode
  items : List CitationItem
  deriving DecidableEq, Repr

inductive Severity where
  | error
  | warning
  | info
  deriving DecidableEq, Repr

structure Diagnostic where
  code : CleanText
  severity : Severity
  recordId : Option RecordId := none
  message : CleanText
  deriving DecidableEq, Repr

def missingDiag (code : String) (msg : String) (id : RecordId) (sev : Severity := .error)
    (hc : isCleanChars code.toList = true := by decide)
    (hm : isCleanChars msg.toList = true := by decide) : Diagnostic :=
  { code := CleanText.mkClean code hc
    severity := sev
    recordId := some id
    message := CleanText.mkClean msg hm }

inductive Verdict where
  | ready
  | needsInput
  | refused
  deriving DecidableEq, Repr

structure RenderedCluster where
  id : CleanText
  content : StyledText
  deriving DecidableEq, Repr

structure RenderedEntry where
  recordId : RecordId
  content : StyledText
  deriving DecidableEq, Repr

structure RenderedNote where
  number : Nat
  clusterId : CleanText
  content : StyledText
  deriving DecidableEq, Repr

structure DocumentPlan where
  verdict : Verdict
  renderedClusters : List RenderedCluster
  bibliography : List RenderedEntry
  diagnostics : List Diagnostic
  notes : List RenderedNote := []
  deriving DecidableEq, Repr

end CampCite.Core
