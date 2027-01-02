import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.Ch13_Ordering
import CampCite.Chicago18.Sections.Ch14_Common
import CampCite.Chicago18.Sections.Ch14_Books
import CampCite.Chicago18.Sections.Ch14_Periodicals
import CampCite.Chicago18.Sections.Ch14_WebSocial
import CampCite.Chicago18.Sections.Ch14_PersonalAI
import CampCite.Chicago18.Sections.Ch14_Unpublished
import CampCite.Chicago18.Sections.Ch14_MediaRef
import CampCite.Chicago18.Sections.Ch14_LegalSecondary

namespace CampCite.Chicago18

open CampCite.Core
open CampCite.Chicago18.Sections.Ch14_Common

def formatBibSegments (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    List ChicagoSegment :=
  if r.chicagoSection.isRefused || r.isNoteOrTextOnly then []
  else
    let effSuf := effectiveSuffix sys suffix
    let nr := FormatNormalize.normalizeRecord r
    match nr.chicagoSection with
    | .ch14_book => Sections.Ch14_Books.formatBibEntryBook sys effSuf nr
    | .ch14_ebook => Sections.Ch14_Books.formatBibEntryEbook sys effSuf nr
    | .ch14_edited_book => Sections.Ch14_Books.formatBibEntryEditedBook sys effSuf nr
    | .ch14_book_chapter => Sections.Ch14_Books.formatBibEntryBookChapter sys effSuf nr
    | .ch14_translated_book => Sections.Ch14_Books.formatBibEntryTranslatedBook sys effSuf nr
    | .ch14_multivolume => Sections.Ch14_Books.formatBibEntryMultivolume sys effSuf nr
    | .ch14_journal => Sections.Ch14_Periodicals.formatBibEntryJournal sys effSuf nr
    | .ch14_magazine => Sections.Ch14_Periodicals.formatBibEntryMagazine sys effSuf nr
    | .ch14_newspaper => Sections.Ch14_Periodicals.formatBibEntryNewspaper sys effSuf nr
    | .ch14_book_review => Sections.Ch14_Periodicals.formatBibEntryBookReview sys effSuf nr
    | .ch14_website => Sections.Ch14_WebSocial.formatBibEntryWebsite sys effSuf nr
    | .ch14_blog => Sections.Ch14_WebSocial.formatBibEntryBlog sys effSuf nr
    | .ch14_social => Sections.Ch14_WebSocial.formatBibEntrySocial sys effSuf nr
    | .ch14_personal_comm => Sections.Ch14_PersonalAI.formatBibEntryPersonalComm sys effSuf nr
    | .ch14_generative_ai => Sections.Ch14_PersonalAI.formatBibEntryGenAI sys effSuf nr
    | .ch14_thesis => Sections.Ch14_Unpublished.formatBibEntryThesis sys effSuf nr
    | .ch14_conference_paper => Sections.Ch14_Unpublished.formatBibEntryConferencePaper sys effSuf nr
    | .ch14_report => Sections.Ch14_Unpublished.formatBibEntryReport sys effSuf nr
    | .ch14_audiovisual => Sections.Ch14_MediaRef.formatBibEntryAudiovisual sys effSuf nr
    | .ch14_dataset_software => Sections.Ch14_MediaRef.formatBibEntryDatasetSoftware sys effSuf nr
    | .ch14_encyclopedia => Sections.Ch14_MediaRef.formatBibEntryEncyclopedia sys effSuf nr
    | .ch14_legal_case => Sections.Ch14_LegalSecondary.formatBibEntryLegalCase sys effSuf nr
    | .ch14_statute => Sections.Ch14_LegalSecondary.formatBibEntryStatute sys effSuf nr
    | .ch14_secondary => Sections.Ch14_LegalSecondary.formatBibEntrySecondary sys effSuf nr
    | .explicitlyUnsupported _ => []

def renderBibEntry (sys : ChicagoSystem) (suffix : Option Char) (r : Chicago18Record) :
    RenderedEntry :=
  { recordId := r.id
    content := renderSegments (formatBibSegments sys suffix r) }

def bibliographyRecords (idx : ChicagoDocIndex) (records : List Chicago18Record) :
    List Chicago18Record :=
  let eligible := (records.map FormatNormalize.normalizeRecord).filter fun r =>
    includeInBibliography r && !idx.isDuplicateId r.id
  sortRecords eligible

def renderBibliographyWithIndex (idx : ChicagoDocIndex) (records : List Chicago18Record) :
    List RenderedEntry :=
  (bibliographyRecords idx records).map fun r =>
    renderBibEntry idx.system (idx.suffixFor r.id) r

end CampCite.Chicago18
