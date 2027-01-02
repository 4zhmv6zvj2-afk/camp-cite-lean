import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Ch13_Notes
import CampCite.Chicago18.Ch13_AuthorDate
import CampCite.Chicago18.Bibliography
import CampCite.Chicago18.Audit

namespace CampCite.Chicago18

open CampCite.Core

def planDocument (doc : Chicago18Document) : DocumentPlan :=
  let isRefused := doc.records.any (fun r => r.chicagoSection.isRefused)
  let idx := buildChicagoDocIndex doc.system doc.records
  let diags := Audit.diagnoseDocumentWithIndex idx doc
  let verdict := Audit.computeVerdict doc diags
  if isRefused then
    { verdict := verdict
      renderedClusters := []
      bibliography := []
      diagnostics := diags
      notes := [] }
  else
    let bib := renderBibliographyWithIndex idx doc.records
    match doc.system with
    | .notesBib =>
      { verdict := verdict
        renderedClusters := Notes.renderSuperscriptClusters doc.clusters
        bibliography := bib
        diagnostics := diags
        notes := Notes.renderNotesWithIndex idx doc.clusters }
    | .authorDate =>
      { verdict := verdict
        renderedClusters := AuthorDate.renderClustersWithIndex idx doc.clusters
        bibliography := bib
        diagnostics := diags
        notes := [] }

end CampCite.Chicago18
