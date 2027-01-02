import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.Ch05_Formats
import CampCite.MLA9.Ch05_Sort
import CampCite.MLA9.Ch06_Disambiguate

namespace CampCite.MLA9

open CampCite.Core
open CampCite.MLA9.FormatText

/-- Render MLA 9th Works Cited list: filter included, sort alphabetically, then apply `———.` pass. -/
def renderBibliography (records : List MLARecord) : List RenderedEntry :=
  let ordered := sortRecords (records.filter includeInWorksCited)
  let flagged := applyThreeEmDashFlags ordered
  flagged.map fun (r, useDash) =>
    { recordId := r.id, content := Ch05_Formats.renderReference useDash r }

end CampCite.MLA9
