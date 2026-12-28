import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.InText
import CampCite.CTR13.Bibliography
import CampCite.CTR13.Audit

namespace CampCite.CTR13

open CampCite.Core

/-- Top-level deterministic CTR 13th document referencing kernel. -/
def planDocument (doc : CitationDocument) : DocumentPlan :=
  let isRefused := doc.records.any (fun r => r.ctrSection.isUnsupported)
  let idx := buildDocIndex doc.records doc.clusters
  let diags := Audit.diagnoseDocumentWithIndex idx doc
  let verdict := Audit.computeVerdict doc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then []
    else renderBibliographyFast idx doc.listAllAuthorsInRefs doc.records doc.forceAccessedWithDoi
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.CTR13
