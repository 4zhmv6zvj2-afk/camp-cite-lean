import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.InText
import CampCite.CTR13.Bibliography
import CampCite.CTR13.Audit

namespace CampCite.CTR13

open CampCite.Core

/-- Top-level deterministic CTR 13th document referencing kernel. -/
def planDocument (doc : CitationDocument) : DocumentPlan :=
  let diags := Audit.diagnoseDocument doc
  let verdict := Audit.computeVerdict doc diags
  let clusters := doc.clusters.map (InText.renderCluster doc.records doc.clusters)
  let bib := renderBibliography doc.listAllAuthorsInRefs doc.records doc.clusters
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.CTR13
