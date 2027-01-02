import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecI_Numbering
import CampCite.IEEE.Sections.II_A_Blogs
import CampCite.IEEE.Sections.II_B_Books
import CampCite.IEEE.Sections.II_C_Conferences
import CampCite.IEEE.Sections.II_D_Course
import CampCite.IEEE.Sections.II_E_Datasets
import CampCite.IEEE.Sections.II_F_Handbooks
import CampCite.IEEE.Sections.II_G_Lectures
import CampCite.IEEE.Sections.II_H_Legal
import CampCite.IEEE.Sections.II_I_Manuals
import CampCite.IEEE.Sections.II_J_News
import CampCite.IEEE.Sections.II_K_OnlineVideo
import CampCite.IEEE.Sections.II_L_Patent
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
    | .secII_A_blog => Sections.II_A_Blogs.formatBlog nr
    | .secII_B_book => Sections.II_B_Books.formatBook nr
    | .secII_B_book_chapter => Sections.II_B_Books.formatBookChapter nr
    | .secII_C_presented => Sections.II_C_Conferences.formatPresented nr
    | .secII_C_proceedings => Sections.II_C_Conferences.formatProceedings nr
    | .secII_C_online_paper => Sections.II_C_Conferences.formatOnlinePaper nr
    | .secII_D_course => Sections.II_D_Course.formatCourse nr
    | .secII_D_coursepack => Sections.II_D_Course.formatCoursepack nr
    | .secII_E_dataset => Sections.II_E_Datasets.formatDataset nr
    | .secII_F_handbook => Sections.II_F_Handbooks.formatHandbook nr
    | .secII_G_lecture_notes => Sections.II_G_Lectures.formatLectureNotes nr
    | .secII_G_lecture_online => Sections.II_G_Lectures.formatLectureOnline nr
    | .secII_H_case => Sections.II_H_Legal.formatCase nr
    | .secII_H_law => Sections.II_H_Legal.formatLaw nr
    | .secII_I_manual_print => Sections.II_I_Manuals.formatManualPrint nr
    | .secII_I_manual_online => Sections.II_I_Manuals.formatManualOnline nr
    | .secII_J_news => Sections.II_J_News.formatNews nr
    | .secII_K_online_video => Sections.II_K_OnlineVideo.formatOnlineVideo nr
    | .secII_L_patent => Sections.II_L_Patent.formatPatent nr
    | .secII_L_patent_online => Sections.II_L_Patent.formatPatentOnline nr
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

def prefixNumText (num : Nat) : CleanText :=
  concatCleanLinear [ct "[", CleanText.ofNat num, ct "] "]

def renderNumberedReference (num : Nat) (r : IEEERecord) : StyledText :=
  let body := formatReferenceSegments r
  if body.isEmpty then []
  else
    let pref := prefixNumText num
    match renderSegments body with
    | [] => [StyledText.plainRun pref]
    | { style := .plain, text := t } :: rest =>
      StyledText.plainRun (CleanText.append pref t) :: rest
    | runs =>
      StyledText.plainRun pref :: runs

def renderBibliographyWithIndex (idx : IEEEDocIndex) : List RenderedEntry :=
  idx.orderedBibliography.map fun (num, r) =>
    { recordId := r.id, content := renderNumberedReference num r }

end CampCite.IEEE
