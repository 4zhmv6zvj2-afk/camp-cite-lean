import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.UNSW_Sort
import CampCite.HarvardAU.UNSW_Disambiguate
import CampCite.HarvardAU.UNSW_Books
import CampCite.HarvardAU.UNSW_Journals

namespace CampCite.HarvardAU

open CampCite.Core

def formatReferenceSegments (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  if r.harvardSection.isRefused then []
  else
    let nr := FormatNormalize.normalizeRecord r
    match nr.harvardSection with
    | .unsw_journal => UNSW_Journals.formatJournal nr suffix
    | .unsw_book => UNSW_Books.formatBook nr suffix
    | .unsw_book_chapter => UNSW_Books.formatBookChapter nr suffix
    | _ => []

def renderReference (r : HarvardAURecord) (suffix : Option Char) : StyledText :=
  FormatCommon.renderSegments (formatReferenceSegments r suffix)

def renderBibliographyFast (idx : HarvardAUDocIndex) (records : List HarvardAURecord) :
    List RenderedEntry :=
  let ordered := sortRecords (records.filter includeInBibliography)
  ordered.map fun r =>
    { recordId := r.id, content := renderReference r (idx.suffixFor r.id) }

def renderBibliography (records : List HarvardAURecord) : List RenderedEntry :=
  let idx := buildHarvardAUDocIndex records
  renderBibliographyFast idx records

end CampCite.HarvardAU
