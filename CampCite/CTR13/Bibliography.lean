import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.Reference
import CampCite.CTR13.Disambiguate

namespace CampCite.CTR13

open CampCite.Core

def renderBibliographyFast (idx : DocIndex) (listAll : Bool) (records : List CTRRecord)
    (forceAccessedWithDoi : Bool := false) : List RenderedEntry :=
  let keyed := (records.filter includeInBibliography).map fun r =>
    let suf := idx.suffixFor r.id
    (makeBibSortKey suf r, suf, r)
  let ordered := mergeSort (fun a b => cmpBibSortKey a.1 b.1) keyed
  ordered.map fun (_, suf, r) =>
    { recordId := r.id, content := renderReference listAll r suf forceAccessedWithDoi }

def renderBibliography (listAll : Bool) (records : List CTRRecord)
    (clusters : List CitationCluster := [])
    (forceAccessedWithDoi : Bool := false) : List RenderedEntry :=
  let idx := buildDocIndex records clusters
  renderBibliographyFast idx listAll records forceAccessedWithDoi

end CampCite.CTR13
