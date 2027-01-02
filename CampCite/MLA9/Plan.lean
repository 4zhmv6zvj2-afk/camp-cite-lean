import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.Ch06_Disambiguate
import CampCite.MLA9.Ch06_InText
import CampCite.MLA9.Bibliography
import CampCite.MLA9.Audit

namespace CampCite.MLA9

open CampCite.Core

/-- Strip `accessedDate` on offline records for structural non-interference. -/
def stripOfflineAccessed (r : MLARecord) : MLARecord :=
  if hasOnlinePresence r then r else { r with accessedDate := none }

def planDocument (doc : MLADocument) : DocumentPlan :=
  let recs := doc.records.map stripOfflineAccessed
  let normDoc : MLADocument := { doc with records := recs }
  let isRefused := recs.any (fun r => r.mlaSection.isUnsupported)
  let idx := buildMLADocIndex recs
  let diags := Audit.diagnoseDocumentWithIndex idx normDoc
  let verdict := Audit.computeVerdict normDoc diags
  let clusters := if isRefused then [] else InText.renderClustersWithIndex idx doc.clusters
  let bib := if isRefused then [] else renderBibliography recs
  { verdict := verdict
    renderedClusters := clusters
    bibliography := bib
    diagnostics := diags
    notes := [] }

end CampCite.MLA9
