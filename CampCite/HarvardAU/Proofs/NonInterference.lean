import CampCite.HarvardAU.Plan
import CampCite.HarvardAU.Proofs.Totality

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

theorem secondaryOnly_not_in_bibliography (rs : List HarvardAURecord) (r : HarvardAURecord)
    (hSec : r.secondaryOnly = true) (e : RenderedEntry) (he : e ∈ renderBibliography rs)
    (hUniq : ∀ x ∈ rs, x.id = r.id → x = r) : e.recordId ≠ r.id := by
  intro hId
  obtain ⟨x, hxMem, hxId, hxInc⟩ := renderBibliography_only_included rs e he
  have hxEq : x = r := hUniq x hxMem (hxId.trans hId)
  rw [hxEq] at hxInc
  have hExcl : includeInBibliography r = false := secondaryOnly_excluded r hSec
  rw [hExcl] at hxInc
  cases hxInc

theorem inTextOnly_not_in_bibliography (rs : List HarvardAURecord) (r : HarvardAURecord)
    (hInText : r.inTextOnly = true) (e : RenderedEntry) (he : e ∈ renderBibliography rs)
    (hUniq : ∀ x ∈ rs, x.id = r.id → x = r) : e.recordId ≠ r.id := by
  intro hId
  obtain ⟨x, hxMem, hxId, hxInc⟩ := renderBibliography_only_included rs e he
  have hxEq : x = r := hUniq x hxMem (hxId.trans hId)
  rw [hxEq] at hxInc
  have hExcl : includeInBibliography r = false := inTextOnly_excluded r hInText
  rw [hExcl] at hxInc
  cases hxInc

theorem book_ignores_unused_fields (r : HarvardAURecord) (hSec : r.harvardSection = .unsw_book)
    (suf : Option Char)
    (cd1 cd2 : Option PartialDate) (lc1 lc2 : Option CleanText)
    (ct1 ct2 : Option CleanText) (jr1 jr2 : Option CleanText)
    (hd1 hd2 : Option CleanText) (ax1 ax2 : Option CleanText) :
    renderReference
      { r with conferenceDate := cd1, legalCitation := lc1, court := ct1,
               jurisdiction := jr1, handle := hd1, arxivId := ax1 } suf =
    renderReference
      { r with conferenceDate := cd2, legalCitation := lc2, court := ct2,
               jurisdiction := jr2, handle := hd2, arxivId := ax2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem journal_ignores_unused_fields (r : HarvardAURecord) (hSec : r.harvardSection = .unsw_journal)
    (suf : Option Char)
    (ed1 ed2 : Option CleanText) (pp1 pp2 : Option CleanText)
    (lc1 lc2 : Option CleanText) (ct1 ct2 : Option CleanText) :
    renderReference
      { r with edition := ed1, publisherPlace := pp1, legalCitation := lc1, court := ct1 } suf =
    renderReference
      { r with edition := ed2, publisherPlace := pp2, legalCitation := lc2, court := ct2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem film_ignores_creators_and_editors (r : HarvardAURecord) (hSec : r.harvardSection = .unsw_film)
    (suf : Option Char)
    (cr1 cr2 ed1 ed2 : List Contributor) :
    renderReference { r with creators := cr1, editors := ed1 } suf =
    renderReference { r with creators := cr2, editors := ed2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem case_law_ignores_creators_and_publisherPlace (r : HarvardAURecord)
    (hSec : r.harvardSection = .aglc_case) (suf : Option Char)
    (cr1 cr2 ed1 ed2 : List Contributor) (pp1 pp2 : Option CleanText) :
    renderReference { r with creators := cr1, editors := ed1, publisherPlace := pp1 } suf =
    renderReference { r with creators := cr2, editors := ed2, publisherPlace := pp2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem legislation_ignores_creators_and_court (r : HarvardAURecord)
    (hSec : r.harvardSection = .aglc_legislation) (suf : Option Char)
    (cr1 cr2 ed1 ed2 : List Contributor) (ct1 ct2 : Option CleanText) :
    renderReference { r with creators := cr1, editors := ed1, court := ct1 } suf =
    renderReference { r with creators := cr2, editors := ed2, court := ct2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem ai_tool_ignores_doi_and_publisherPlace (r : HarvardAURecord)
    (hSec : r.harvardSection = .unsw_ai_tool) (suf : Option Char)
    (d1 d2 : Option NormalizedUrl) (pub1 pub2 pp1 pp2 : Option CleanText) :
    renderReference { r with doi := d1, publisher := pub1, publisherPlace := pp1 } suf =
    renderReference { r with doi := d2, publisher := pub2, publisherPlace := pp2 } suf := by
  cases r
  simp only at hSec
  subst hSec
  rfl

end CampCite.HarvardAU.Proofs
