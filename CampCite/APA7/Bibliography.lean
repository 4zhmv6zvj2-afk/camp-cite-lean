import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon
import CampCite.APA7.Ch09_Sort
import CampCite.APA7.Ch08_Disambiguate
import CampCite.APA7.Ch10_Periodicals
import CampCite.APA7.Ch10_Books

namespace CampCite.APA7

open CampCite.Core

def formatReferenceSegments (r : APARecord) (suffix : Option Char) : List APASegment :=
  if r.apaSection.isUnsupported then []
  else
    let nr := FormatNormalize.normalizeRecord r
    match nr.apaSection with
    | .ch10_1_journal => Ch10_Periodicals.format nr suffix
    | .ch10_2_book => Ch10_Books.format nr suffix
    | .explicitlyUnsupported _ => []

def renderReference (r : APARecord) (suffix : Option Char) : StyledText :=
  FormatCommon.renderSegments (formatReferenceSegments r suffix)

def renderBibliographyFast (idx : APADocIndex) (records : List APARecord) : List RenderedEntry :=
  let included := records.filter includeInBibliography
  let keyed := included.map fun r => (makeAPASortKey r, r)
  let ordered := mergeSort
    (fun a b => lexOrd (apaCompareKey a.1 b.1) (cmpCharList a.2.id.chars b.2.id.chars)) keyed
  ordered.map fun (_, r) =>
    { recordId := r.id, content := renderReference r (idx.suffixFor r.id) }

def renderBibliography (records : List APARecord) : List RenderedEntry :=
  let idx := buildAPADocIndex records
  renderBibliographyFast idx records

end CampCite.APA7
