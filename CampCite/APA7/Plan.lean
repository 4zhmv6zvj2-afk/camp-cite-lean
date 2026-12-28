import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.Ch08_InText
import CampCite.APA7.Bibliography
import CampCite.APA7.Audit

namespace CampCite.APA7

open CampCite.Core

/-- APA 7th §9.16: strip `accessedDate` whenever `isDynamicWeb = false` for structural non-interference. -/
def stripStaticAccessed (r : APARecord) : APARecord :=
  if r.isDynamicWeb then r else { r with accessedDate := none }

def planDocument (doc : APADocument) : DocumentPlan :=
  let recs := doc.records.map stripStaticAccessed
  let normDoc : APADocument := { doc with records := recs }
  let isRefused := recs.any (fun r => r.apaSection.isUnsupported)
  let idx := buildAPADocIndex recs
  let diags := Audit.diagnoseDocumentWithIndex idx normDoc
  let verdict := Audit.computeVerdict normDoc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then [] else renderBibliographyFast idx recs
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags }

end CampCite.APA7
