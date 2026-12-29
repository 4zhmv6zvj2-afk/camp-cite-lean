import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatCommon
import CampCite.APA7.Ch09_Sort
import CampCite.APA7.Ch08_Disambiguate
import CampCite.APA7.Ch10_Periodicals
import CampCite.APA7.Ch10_Books
import CampCite.APA7.Ch10_Chapters
import CampCite.APA7.Ch10_Reports
import CampCite.APA7.Ch10_Conferences
import CampCite.APA7.Ch10_Theses
import CampCite.APA7.Ch10_Preprints
import CampCite.APA7.Ch10_DataSoftware
import CampCite.APA7.Ch10_Audiovisual
import CampCite.APA7.Ch10_SocialWeb
import CampCite.APA7.Ch11_Legal

namespace CampCite.APA7

open CampCite.Core

def formatReferenceSegments (r : APARecord) (suffix : Option Char) : List APASegment :=
  if r.apaSection.isUnsupported then []
  else
    let nr := FormatNormalize.normalizeRecord r
    match nr.apaSection with
    | .ch10_1_journal => Ch10_Periodicals.formatJournal nr suffix
    | .ch10_1_magazine => Ch10_Periodicals.formatMagazine nr suffix
    | .ch10_1_newspaper => Ch10_Periodicals.formatNewspaper nr suffix
    | .ch10_1_blog => Ch10_Periodicals.formatBlog nr suffix
    | .ch10_2_book => Ch10_Books.formatBook nr suffix
    | .ch10_2_reference_work => Ch10_Books.formatReferenceWork nr suffix
    | .ch10_3_chapter => Ch10_Chapters.format nr suffix
    | .ch10_4_report => Ch10_Reports.formatReport nr suffix
    | .ch10_4_standard => Ch10_Reports.formatStandard nr suffix
    | .ch10_4_press_release => Ch10_Reports.formatPressRelease nr suffix
    | .ch10_5_proceedings => Ch10_Conferences.formatProceedings nr suffix
    | .ch10_5_presentation => Ch10_Conferences.formatPresentation nr suffix
    | .ch10_6_published => Ch10_Theses.formatPublished nr suffix
    | .ch10_6_unpublished => Ch10_Theses.formatUnpublished nr suffix
    | .ch10_7_review => Ch10_Preprints.formatReview nr suffix
    | .ch10_8_preprint => Ch10_Preprints.formatPreprint nr suffix
    | .ch10_8_manuscript => Ch10_Preprints.formatManuscript nr suffix
    | .ch10_9_dataset => Ch10_DataSoftware.formatDataset nr suffix
    | .ch10_10_software => Ch10_DataSoftware.formatSoftware nr suffix
    | .ch10_10_app => Ch10_DataSoftware.formatApp nr suffix
    | .ch10_10_ai_chat => Ch10_DataSoftware.formatAiChat nr suffix
    | .ch10_10_ai_tool => Ch10_DataSoftware.formatAiTool nr suffix
    | .ch10_12_film => Ch10_Audiovisual.formatFilm nr suffix
    | .ch10_12_tv_episode => Ch10_Audiovisual.formatTvEpisode nr suffix
    | .ch10_13_music => Ch10_Audiovisual.formatMusic nr suffix
    | .ch10_13_podcast => Ch10_Audiovisual.formatPodcast nr suffix
    | .ch10_13_podcast_episode => Ch10_Audiovisual.formatPodcastEpisode nr suffix
    | .ch10_14_video => Ch10_Audiovisual.formatVideo nr suffix
    | .ch10_15_social => Ch10_SocialWeb.formatSocial nr suffix
    | .ch10_16_webpage => Ch10_SocialWeb.formatWebpage nr suffix
    | .ch09_other => Ch10_SocialWeb.formatOther nr suffix
    | .ch11_4_case => Ch11_Legal.formatCase nr suffix
    | .ch11_5_legislation => Ch11_Legal.formatLegislation nr suffix
    | .ch10_11_test_scale => Ch10_DataSoftware.formatTestScale nr suffix
    | .ch11_6_constitutions => Ch11_Legal.formatConstitution nr suffix
    | .ch11_7_admin_reg => Ch11_Legal.formatAdminReg nr suffix
    | .ch11_8_leg_history => Ch11_Legal.formatLegHistory nr suffix
    | .explicitlyUnsupported _ => []

def renderReference (r : APARecord) (suffix : Option Char) : StyledText :=
  FormatCommon.renderSegments (formatReferenceSegments r suffix)

def renderBibliographyFast (idx : APADocIndex) (records : List APARecord) : List RenderedEntry :=
  let ordered := sortRecords (records.filter includeInBibliography)
  ordered.map fun r =>
    { recordId := r.id, content := renderReference r (idx.suffixFor r.id) }

def renderBibliography (records : List APARecord) : List RenderedEntry :=
  let idx := buildAPADocIndex records
  renderBibliographyFast idx records

end CampCite.APA7
