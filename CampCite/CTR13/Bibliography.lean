import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.Reference
import CampCite.CTR13.Disambiguate

namespace CampCite.CTR13

open CampCite.Core

def renderBibliography (listAll : Bool) (records : List CTRRecord)
    (clusters : List CitationCluster := []) : List RenderedEntry :=
  let ordered := sortedIncludedWithSuffix records clusters
  ordered.map fun r =>
    let suffix := assignYearSuffix records clusters r
    { recordId := r.id, content := renderReference listAll r suffix }

end CampCite.CTR13
