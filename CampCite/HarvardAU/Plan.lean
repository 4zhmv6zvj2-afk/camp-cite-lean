import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.UNSW_InText
import CampCite.HarvardAU.Bibliography
import CampCite.HarvardAU.Audit

namespace CampCite.HarvardAU

open CampCite.Core

def planDocument (doc : HarvardAUDocument) : DocumentPlan :=
  let isRefused := doc.records.any (fun r => r.harvardSection.isRefused)
  let idx := buildHarvardAUDocIndex doc.records
  let diags := Audit.diagnoseDocumentWithIndex idx doc
  let verdict := Audit.computeVerdict doc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then [] else renderBibliographyFast idx doc.records
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.HarvardAU
