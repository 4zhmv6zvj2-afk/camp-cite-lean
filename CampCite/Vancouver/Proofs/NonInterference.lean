import CampCite.Vancouver.Plan

namespace CampCite.Vancouver.Proofs

open CampCite.Core
open CampCite.Vancouver
open CampCite.Vancouver.FormatText

theorem personVancouver_ignores_givenName (p : Person) (g1 g2 : Option CleanText) :
    personVancouver { p with givenName := g1 } =
    personVancouver { p with givenName := g2 } := by
  cases p
  rfl

theorem journal_ignores_unused_fields (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch01_journal) (num : Nat)
    (pat1 pat2 pc1 pc2 deg1 deg2 sc1 sc2 lc1 lc2 : Option CleanText)
    (ed1 ed2 : Option PartialDate)
    (en1 en2 el1 el2 pp1 pp2 pub1 pub2 : Option CleanText) :
    renderNumberedReference num
      { r with patentNumber := pat1, patentCountry := pc1, degreeType := deg1,
               scale := sc1, legalCitation := lc1, eventDate := ed1,
               eventName := en1, eventLocation := el1,
               publisherPlace := pp1, publisher := pub1 } =
    renderNumberedReference num
      { r with patentNumber := pat2, patentCountry := pc2, degreeType := deg2,
               scale := sc2, legalCitation := lc2, eventDate := ed2,
               eventName := en2, eventLocation := el2,
               publisherPlace := pp2, publisher := pub2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem book_ignores_unused_fields (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch02_book) (num : Nat)
    (pat1 pat2 pc1 pc2 deg1 deg2 sc1 sc2 lc1 lc2 : Option CleanText)
    (ed1 ed2 : Option PartialDate) (col1 col2 : Option CleanText) :
    renderNumberedReference num
      { r with patentNumber := pat1, patentCountry := pc1, degreeType := deg1,
               scale := sc1, legalCitation := lc1, eventDate := ed1,
               sectionColumn := col1 } =
    renderNumberedReference num
      { r with patentNumber := pat2, patentCountry := pc2, degreeType := deg2,
               scale := sc2, legalCitation := lc2, eventDate := ed2,
               sectionColumn := col2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem patent_ignores_unused_fields (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch07_patent) (num : Nat)
    (deg1 deg2 sc1 sc2 lc1 lc2 col1 col2 : Option CleanText)
    (ed1 ed2 : Option PartialDate) (en1 en2 el1 el2 : Option CleanText) :
    renderNumberedReference num
      { r with degreeType := deg1, scale := sc1, legalCitation := lc1,
               sectionColumn := col1, eventDate := ed1,
               eventName := en1, eventLocation := el1 } =
    renderNumberedReference num
      { r with degreeType := deg2, scale := sc2, legalCitation := lc2,
               sectionColumn := col2, eventDate := ed2,
               eventName := en2, eventLocation := el2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem thesis_ignores_unused_fields (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch05_thesis) (num : Nat)
    (pat1 pat2 pc1 pc2 sc1 sc2 lc1 lc2 col1 col2 : Option CleanText)
    (ed1 ed2 : Option PartialDate) :
    renderNumberedReference num
      { r with patentNumber := pat1, patentCountry := pc1, scale := sc1,
               legalCitation := lc1, sectionColumn := col1, eventDate := ed1 } =
    renderNumberedReference num
      { r with patentNumber := pat2, patentCountry := pc2, scale := sc2,
               legalCitation := lc2, sectionColumn := col2, eventDate := ed2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem dataset_ignores_unused_fields (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch24_dataset) (num : Nat)
    (pat1 pat2 pc1 pc2 deg1 deg2 sc1 sc2 lc1 lc2 col1 col2 : Option CleanText)
    (ed1 ed2 : Option PartialDate) :
    renderNumberedReference num
      { r with patentNumber := pat1, patentCountry := pc1, degreeType := deg1,
               scale := sc1, legalCitation := lc1, sectionColumn := col1,
               eventDate := ed1 } =
    renderNumberedReference num
      { r with patentNumber := pat2, patentCountry := pc2, degreeType := deg2,
               scale := sc2, legalCitation := lc2, sectionColumn := col2,
               eventDate := ed2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem personalComm_ignores_metadata_in_bib (r : VancouverRecord)
    (hSec : r.vancouverSection = .ch13_personal_comm) (num : Nat)
    (pub1 pub2 pp1 pp2 n1 n2 : Option CleanText) (d1 d2 : DateStatus) :
    renderNumberedReference num
      { r with publisher := pub1, publisherPlace := pp1, note := n1, date := d1 } =
    renderNumberedReference num
      { r with publisher := pub2, publisherPlace := pp2, note := n2, date := d2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem refused_record_ignores_metadata (r : VancouverRecord)
    (hRef : r.vancouverSection.isRefused = true) (num : Nat)
    (pub1 pub2 pp1 pp2 rn1 rn2 : Option CleanText) (d1 d2 : DateStatus) :
    renderNumberedReference num
      { r with publisher := pub1, publisherPlace := pp1, reportNumber := rn1, date := d1 } =
    renderNumberedReference num
      { r with publisher := pub2, publisherPlace := pp2, reportNumber := rn2, date := d2 } := by
  simp [renderNumberedReference, formatReferenceText, hRef]

theorem narrative_ignores_unused_bib_fields (r : VancouverRecord)
    (pub1 pub2 pp1 pp2 pat1 pat2 sc1 sc2 lc1 lc2 pmid1 pmid2 : Option CleanText)
    (d1 d2 u1 u2 : Option NormalizedUrl) :
    InText.narrativeLeadText
      { r with publisher := pub1, publisherPlace := pp1, patentNumber := pat1,
               scale := sc1, legalCitation := lc1, pmid := pmid1, doi := d1, url := u1 } =
    InText.narrativeLeadText
      { r with publisher := pub2, publisherPlace := pp2, patentNumber := pat2,
               scale := sc2, legalCitation := lc2, pmid := pmid2, doi := d2, url := u2 } := rfl

end CampCite.Vancouver.Proofs
