import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.InText_Numbering
import CampCite.Vancouver.InText
import CampCite.Vancouver.Bibliography
import CampCite.Vancouver.Audit

namespace CampCite.Vancouver

open CampCite.Core

def planDocument (doc : VancouverDocument) : DocumentPlan :=
  let isRefused := doc.records.any (fun r => r.vancouverSection.isRefused)
  let idx := buildVancouverDocIndex doc
  let diags := Audit.diagnoseDocumentWithIndex idx doc
  let verdict := Audit.computeVerdict doc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then [] else renderBibliographyWithIndex idx
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.Vancouver
