import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.UNSW_Sort
import CampCite.HarvardAU.UNSW_Disambiguate
import CampCite.HarvardAU.UNSW_Books
import CampCite.HarvardAU.UNSW_Journals
import CampCite.HarvardAU.UNSW_Reports
import CampCite.HarvardAU.UNSW_Theses
import CampCite.HarvardAU.UNSW_News
import CampCite.HarvardAU.UNSW_Web
import CampCite.HarvardAU.UNSW_SocialMedia
import CampCite.HarvardAU.UNSW_Audiovisual
import CampCite.HarvardAU.UNSW_Conferences
import CampCite.HarvardAU.UNSW_AI
import CampCite.HarvardAU.Fallback_AGPS6_Conferences
import CampCite.HarvardAU.Fallback_AGPS6_Datasets
import CampCite.HarvardAU.Fallback_AGPS6_Standards
import CampCite.HarvardAU.Fallback_AGPS6_Other
import CampCite.HarvardAU.Fallback_APA_Ch10_Preprints
import CampCite.HarvardAU.Fallback_APA_Ch10_Software
import CampCite.HarvardAU.Fallback_AGLC_Ch02_Cases
import CampCite.HarvardAU.Fallback_AGLC_Ch03_Legislation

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
    | .unsw_report => UNSW_Reports.formatReport nr suffix
    | .unsw_thesis => UNSW_Theses.formatThesis nr suffix
    | .unsw_newspaper => UNSW_News.formatNewspaper nr suffix
    | .unsw_webpage => UNSW_Web.formatWebpage nr suffix
    | .unsw_social_media => UNSW_SocialMedia.formatSocialMedia nr suffix
    | .unsw_film => UNSW_Audiovisual.formatFilm nr suffix
    | .unsw_tv_program => UNSW_Audiovisual.formatTvProgram nr suffix
    | .unsw_tv_episode => UNSW_Audiovisual.formatTvEpisode nr suffix
    | .unsw_online_video => UNSW_Audiovisual.formatOnlineVideo nr suffix
    | .unsw_podcast => UNSW_Audiovisual.formatPodcast nr suffix
    | .unsw_conference_unpublished => UNSW_Conferences.formatConferenceUnpublished nr suffix
    | .unsw_ai_tool => UNSW_AI.formatAiTool nr suffix
    | .unsw_ai_chat => UNSW_AI.formatAiChat nr suffix
    | .agps6_conference_published => Fallback_AGPS6_Conferences.formatConferencePublished nr suffix
    | .agps6_dataset => Fallback_AGPS6_Datasets.formatDataset nr suffix
    | .agps6_standard => Fallback_AGPS6_Standards.formatStandard nr suffix
    | .agps6_other => Fallback_AGPS6_Other.formatOther nr suffix
    | .apa_preprint => Fallback_APA_Ch10_Preprints.formatPreprint nr suffix
    | .apa_software => Fallback_APA_Ch10_Software.formatSoftware nr suffix
    | .apa_mobile_app => Fallback_APA_Ch10_Software.formatMobileApp nr suffix
    | .aglc_case => Fallback_AGLC_Ch02_Cases.formatCase nr suffix
    | .aglc_legislation => Fallback_AGLC_Ch03_Legislation.formatLegislation nr suffix
    | .explicitlyUnsupported _ => []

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
