import CampCite.Chicago18.Plan

namespace CampCite.Chicago18.Proofs

open CampCite.Core
open CampCite.Chicago18
open CampCite.Chicago18.FormatText
open CampCite.Chicago18.Sections.Ch14_Common

theorem shouldEmitPlace_ge_1900 (d : PartialDate) (hGe : d.year ≥ 1900) :
    shouldEmitPlace (.published d) = false ∧ shouldEmitPlace (.advanceOnline d) = false := by
  unfold shouldEmitPlace
  have hNotLt : ¬(d.year < 1900) := by omega
  simp [hNotLt]

theorem shouldEmitPlace_undated :
    shouldEmitPlace .noDate = false ∧
    shouldEmitPlace .forthcoming = false ∧
    shouldEmitPlace .inPress = false := ⟨rfl, rfl, rfl⟩

theorem formatPlacePublisherChicago_independent_of_place (ds : DateStatus)
    (hNoEmit : shouldEmitPlace ds = false) (p1 p2 pub : Option CleanText) :
    formatPlacePublisherChicago ds p1 pub = formatPlacePublisherChicago ds p2 pub := by
  rw [formatPlacePublisherChicago_of_not_emit ds p1 pub hNoEmit,
      formatPlacePublisherChicago_of_not_emit ds p2 pub hNoEmit]

theorem publisherPlace_nonInterference_book_note (r : Chicago18Record)
    (hSec : r.chicagoSection = .ch14_book)
    (hNoEmit : shouldEmitPlace r.date = false)
    (p1 p2 : Option CleanText) (loc : Option Locator) :
    Notes.formatFullNoteSegments { r with publisherPlace := p1 } loc =
    Notes.formatFullNoteSegments { r with publisherPlace := p2 } loc := by
  cases r with
  | mk id sec cr ed tr he dt od ad ti tp st ct rw ra edn sr vol tv iss ch lp pub pp inst cn cl cd rn ver gn md hn pl lc crt jur os nt doi url =>
    simp only at hSec hNoEmit
    subst hSec
    simp only [Notes.formatFullNoteSegments, Notes.formatFullNoteNormalized,
      Chicago18Section.isRefused, Chicago18Section.isUnsupported,
      Chicago18Section.isImplemented, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      FormatNormalize.normalizeRecord, FormatNormalize.normalizeOptionalFields,
      Sections.Ch14_Books.formatFullNoteBook, Sections.Ch14_Books.formatBookBaseNote,
      formatPlacePublisherChicago_of_not_emit dt _ _ hNoEmit]
    rfl

theorem publisherPlace_nonInterference_book_bib (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (hSec : r.chicagoSection = .ch14_book)
    (hNoEmit : shouldEmitPlace r.date = false) (p1 p2 : Option CleanText) :
    formatBibSegments sys suf { r with publisherPlace := p1 } =
    formatBibSegments sys suf { r with publisherPlace := p2 } := by
  cases r with
  | mk id sec cr ed tr he dt od ad ti tp st ct rw ra edn sr vol tv iss ch lp pub pp inst cn cl cd rn ver gn md hn pl lc crt jur os nt doi url =>
    simp only at hSec hNoEmit
    subst hSec
    simp only [formatBibSegments, Chicago18Section.isRefused, Chicago18Section.isUnsupported,
      Chicago18Section.isImplemented, Chicago18Record.isNoteOrTextOnly,
      Chicago18Section.isNoteOrTextOnly, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      FormatNormalize.normalizeRecord, FormatNormalize.normalizeOptionalFields,
      Sections.Ch14_Books.formatBibEntryBook, Sections.Ch14_Books.formatBookBaseBib,
      formatPlacePublisherChicago_of_not_emit dt _ _ hNoEmit]
    rfl

theorem publisherPlace_nonInterference_ge_1900 (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (d : PartialDate) (hSec : r.chicagoSection = .ch14_book)
    (hDate : r.date = .published d) (hGe : d.year ≥ 1900)
    (p1 p2 : Option CleanText) (loc : Option Locator) :
    Notes.formatFullNoteSegments { r with publisherPlace := p1 } loc =
      Notes.formatFullNoteSegments { r with publisherPlace := p2 } loc ∧
    formatBibSegments sys suf { r with publisherPlace := p1 } =
      formatBibSegments sys suf { r with publisherPlace := p2 } := by
  have hNoEmit : shouldEmitPlace r.date = false := by
    rw [hDate]; exact (shouldEmitPlace_ge_1900 d hGe).1
  exact ⟨publisherPlace_nonInterference_book_note r hSec hNoEmit p1 p2 loc,
         publisherPlace_nonInterference_book_bib sys suf r hSec hNoEmit p1 p2⟩

theorem publisherPlace_nonInterference_book_chapter (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (hSec : r.chicagoSection = .ch14_book_chapter)
    (hNoEmit : shouldEmitPlace r.date = false) (p1 p2 : Option CleanText) (loc : Option Locator) :
    Notes.formatFullNoteSegments { r with publisherPlace := p1 } loc =
      Notes.formatFullNoteSegments { r with publisherPlace := p2 } loc ∧
    formatBibSegments sys suf { r with publisherPlace := p1 } =
      formatBibSegments sys suf { r with publisherPlace := p2 } := by
  cases r with
  | mk id sec cr ed tr he dt od ad ti tp st ct rw ra edn sr vol tv iss ch lp pub pp inst cn cl cd rn ver gn md hn pl lc crt jur os nt doi url =>
    simp only at hSec hNoEmit
    subst hSec
    refine ⟨?_, ?_⟩
    . simp only [Notes.formatFullNoteSegments, Notes.formatFullNoteNormalized,
        Chicago18Section.isRefused, Chicago18Section.isUnsupported,
        Chicago18Section.isImplemented, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        FormatNormalize.normalizeRecord, FormatNormalize.normalizeOptionalFields,
        Sections.Ch14_Books.formatFullNoteBookChapter,
        formatPlacePublisherChicago_of_not_emit dt _ _ hNoEmit]
      rfl
    . simp only [formatBibSegments, Chicago18Section.isRefused, Chicago18Section.isUnsupported,
        Chicago18Section.isImplemented, Chicago18Record.isNoteOrTextOnly,
        Chicago18Section.isNoteOrTextOnly, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        FormatNormalize.normalizeRecord, FormatNormalize.normalizeOptionalFields,
        Sections.Ch14_Books.formatBibEntryBookChapter,
        formatPlacePublisherChicago_of_not_emit dt _ _ hNoEmit]
      rfl

theorem notesBib_suffix_nonInterference (r : Chicago18Record) (suf1 suf2 : Option Char) :
    formatBibSegments .notesBib suf1 r = formatBibSegments .notesBib suf2 r := by
  simp [formatBibSegments, effectiveSuffix]

theorem refused_record_formats_empty (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (loc : Option Locator) (hRef : r.chicagoSection.isRefused = true) :
    Notes.formatFullNoteSegments r loc = [] ∧
    Notes.formatShortNoteSegments r loc = [] ∧
    formatBibSegments sys suf r = [] := by
  simp [Notes.formatFullNoteSegments, Notes.formatShortNoteSegments, formatBibSegments, hRef]

theorem book_chapter_bib_ignores_locator (sys : ChicagoSystem) (suf : Option Char)
    (r : Chicago18Record) (hSec : r.chicagoSection = .ch14_book_chapter)
    (loc1 loc2 : Option Locator) :
    formatBibSegments sys suf { r with locator := loc1 } =
    formatBibSegments sys suf { r with locator := loc2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

end CampCite.Chicago18.Proofs
