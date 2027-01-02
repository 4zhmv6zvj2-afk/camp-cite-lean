import CampCite.IEEE.Plan

namespace CampCite.IEEE.Proofs

open CampCite.Core
open CampCite.IEEE

theorem book_ignores_unused_fields (r : IEEERecord) (hSec : r.ieeeSection = .secII_B_book)
    (num : Nat)
    (ax1 ax2 pat1 pat2 std1 std2 : Option CleanText)
    (cd1 cd2 : Option PartialDate)
    (lc1 lc2 ct1 ct2 jr1 jr2 : Option CleanText) :
    renderNumberedReference num
      { r with arxivId := ax1, patentNumber := pat1, standardNumber := std1,
               conferenceDate := cd1, legalCitation := lc1, court := ct1, jurisdiction := jr1 } =
    renderNumberedReference num
      { r with arxivId := ax2, patentNumber := pat2, standardNumber := std2,
               conferenceDate := cd2, legalCitation := lc2, court := ct2, jurisdiction := jr2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem periodical_ignores_unused_fields (r : IEEERecord)
    (hSec : r.ieeeSection = .secII_M_periodical) (num : Nat)
    (ax1 ax2 pat1 pat2 std1 std2 ed1 ed2 : Option CleanText)
    (cd1 cd2 : Option PartialDate)
    (lc1 lc2 ct1 ct2 : Option CleanText) :
    renderNumberedReference num
      { r with arxivId := ax1, patentNumber := pat1, standardNumber := std1, edition := ed1,
               conferenceDate := cd1, legalCitation := lc1, court := ct1 } =
    renderNumberedReference num
      { r with arxivId := ax2, patentNumber := pat2, standardNumber := std2, edition := ed2,
               conferenceDate := cd2, legalCitation := lc2, court := ct2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem standard_ignores_legal_and_patent_fields (r : IEEERecord)
    (hSec : r.ieeeSection = .secII_P_standard) (num : Nat)
    (ct1 ct2 lc1 lc2 jr1 jr2 pat1 pat2 ax1 ax2 : Option CleanText)
    (cd1 cd2 : Option PartialDate) :
    renderNumberedReference num
      { r with court := ct1, legalCitation := lc1, jurisdiction := jr1,
               patentNumber := pat1, arxivId := ax1, conferenceDate := cd1 } =
    renderNumberedReference num
      { r with court := ct2, legalCitation := lc2, jurisdiction := jr2,
               patentNumber := pat2, arxivId := ax2, conferenceDate := cd2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem blog_ignores_conference_patent_and_legal_fields (r : IEEERecord)
    (hSec : r.ieeeSection = .secII_A_blog) (num : Nat)
    (cd1 cd2 : Option PartialDate)
    (cn1 cn2 cl1 cl2 pat1 pat2 lc1 lc2 ct1 ct2 : Option CleanText) :
    renderNumberedReference num
      { r with conferenceDate := cd1, conferenceName := cn1, conferenceLocation := cl1,
               patentNumber := pat1, legalCitation := lc1, court := ct1 } =
    renderNumberedReference num
      { r with conferenceDate := cd2, conferenceName := cn2, conferenceLocation := cl2,
               patentNumber := pat2, legalCitation := lc2, court := ct2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem dataset_ignores_legal_patent_and_conference_fields (r : IEEERecord)
    (hSec : r.ieeeSection = .secII_E_dataset) (num : Nat)
    (ct1 ct2 lc1 lc2 pat1 pat2 ax1 ax2 : Option CleanText)
    (cd1 cd2 : Option PartialDate) :
    renderNumberedReference num
      { r with court := ct1, legalCitation := lc1, patentNumber := pat1,
               arxivId := ax1, conferenceDate := cd1 } =
    renderNumberedReference num
      { r with court := ct2, legalCitation := lc2, patentNumber := pat2,
               arxivId := ax2, conferenceDate := cd2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem arxiv_ignores_patent_standard_and_legal_fields (r : IEEERecord)
    (hSec : r.ieeeSection = .secII_S_preprint_arxiv) (num : Nat)
    (pat1 pat2 std1 std2 ct1 ct2 lc1 lc2 cc1 cc2 : Option CleanText)
    (cd1 cd2 : Option PartialDate) :
    renderNumberedReference num
      { r with patentNumber := pat1, standardNumber := std1, court := ct1,
               legalCitation := lc1, courseCode := cc1, conferenceDate := cd1 } =
    renderNumberedReference num
      { r with patentNumber := pat2, standardNumber := std2, court := ct2,
               legalCitation := lc2, courseCode := cc2, conferenceDate := cd2 } := by
  cases r
  simp only at hSec
  subst hSec
  rfl

theorem narrative_ignores_unused_bib_fields (r : IEEERecord)
    (pub1 pub2 pp1 pp2 ax1 ax2 pat1 pat2 std1 std2 : Option CleanText)
    (d1 d2 u1 u2 : Option NormalizedUrl) :
    InText.narrativeLeadSegments
      { r with publisher := pub1, publisherPlace := pp1, arxivId := ax1,
               patentNumber := pat1, standardNumber := std1, doi := d1, url := u1 } =
    InText.narrativeLeadSegments
      { r with publisher := pub2, publisherPlace := pp2, arxivId := ax2,
               patentNumber := pat2, standardNumber := std2, doi := d2, url := u2 } := rfl

end CampCite.IEEE.Proofs
