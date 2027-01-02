import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecI_Numbering
import CampCite.IEEE.Sections.II_B_Books
import CampCite.IEEE.Sections.II_M_Periodicals
import CampCite.IEEE.Sections.II_N_Reports
import CampCite.IEEE.Sections.II_O_Software
import CampCite.IEEE.Sections.II_P_Standards
import CampCite.IEEE.Sections.II_Q_Theses
import CampCite.IEEE.Sections.II_R_USGovernment
import CampCite.IEEE.Sections.II_S_Unpublished
import CampCite.IEEE.Sections.II_T_Websites

namespace CampCite.IEEE

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatCommon

def formatReferenceSegments (r : IEEERecord) : List IEEESegment :=
  if r.ieeeSection.isRefused then []
  else
    let nr := FormatNormalize.normalizeRecord r
    match nr.ieeeSection with
    | .secII_B_book => Sections.II_B_Books.formatBook nr
    | .secII_B_book_chapter => Sections.II_B_Books.formatBookChapter nr
    | .secII_M_periodical => Sections.II_M_Periodicals.formatPeriodical nr
    | .secII_M_virtual_journal => Sections.II_M_Periodicals.formatVirtualJournal nr
    | .secII_N_report => Sections.II_N_Reports.formatReport nr
    | .secII_O_software => Sections.II_O_Software.formatSoftware nr
    | .secII_P_standard => Sections.II_P_Standards.formatStandard nr
    | .secII_Q_thesis => Sections.II_Q_Theses.formatThesis nr
    | .secII_R_us_government => Sections.II_R_USGovernment.formatUSGovernment nr
    | .secII_S_private_comm => Sections.II_S_Unpublished.formatPrivateComm nr
    | .secII_S_unpublished => Sections.II_S_Unpublished.formatUnpublished nr
    | .secII_S_preprint_arxiv => Sections.II_S_Unpublished.formatPreprintArxiv nr
    | .secII_T_website => Sections.II_T_Websites.formatWebsite nr
    | .secII_T_social_media => Sections.II_T_Websites.formatSocialMedia nr
    | _ => []

def renderNumberedReference (num : Nat) (r : IEEERecord) : StyledText :=
  let body := formatReferenceSegments r
  if body.isEmpty then []
  else
    let prefixSeg := IEEESegment.plain (concatCleanLinear [ct "[", CleanText.ofNat num, ct "] "])
    renderSegments (prefixSeg :: body)

def renderBibliographyWithIndex (idx : IEEEDocIndex) : List RenderedEntry :=
  idx.orderedBibliography.map fun (num, r) =>
    { recordId := r.id, content := renderNumberedReference num r }

end CampCite.IEEE
