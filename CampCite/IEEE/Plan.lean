import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.SecI_Numbering
import CampCite.IEEE.SecI_InText
import CampCite.IEEE.Bibliography
import CampCite.IEEE.Audit

namespace CampCite.IEEE

open CampCite.Core

def planDocument (doc : IEEEDocument) : DocumentPlan :=
  let isRefused := doc.records.any (fun r => r.ieeeSection.isRefused)
  let idx := buildIEEEDocIndex doc
  let diags := Audit.diagnoseDocumentWithIndex idx doc
  let verdict := Audit.computeVerdict doc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then [] else renderBibliographyWithIndex idx
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.IEEE
