import CampCite.HarvardAU.Plan

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

theorem renderBibliography_only_included (rs : List HarvardAURecord)
    (e : RenderedEntry) (he : e ∈ renderBibliography rs) :
    ∃ r ∈ rs, r.id = e.recordId ∧ includeInBibliography r = true := by
  unfold renderBibliography renderBibliographyFast sortRecords at he
  rw [List.mem_map] at he
  rcases he with ⟨r, hrMem, hrEq⟩
  rw [List.mem_map] at hrMem
  rcases hrMem with ⟨p, hpMem, rfl⟩
  rw [mem_mergeSort, List.mem_map] at hpMem
  rcases hpMem with ⟨r', hr'Mem, rfl⟩
  rw [List.mem_filter] at hr'Mem
  exact ⟨r', hr'Mem.1, congrArg RenderedEntry.recordId hrEq, hr'Mem.2⟩

theorem planDocument_clusters_allClean (doc : HarvardAUDocument) :
    (planDocument doc).renderedClusters.all (fun c => StyledText.allClean c.content) = true := by
  rw [List.all_eq_true]
  intro c _
  exact StyledText.allClean_of_runs c.content

theorem planDocument_bib_allClean (doc : HarvardAUDocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.allClean e.content) = true := by
  rw [List.all_eq_true]
  intro e _
  exact StyledText.allClean_of_runs e.content

theorem planDocument_bib_normalized (doc : HarvardAUDocument) :
    (planDocument doc).bibliography.all (fun e => StyledText.isNormalized e.content) = true := by
  unfold planDocument
  by_cases hRef : doc.records.any (fun r => r.harvardSection.isRefused) = true
  . simp [hRef]
  . simp only [hRef, Bool.false_eq_true, ↓reduceIte, renderBibliographyFast, List.all_map]
    rw [List.all_eq_true]
    intro p _
    exact StyledText.normalize_isNormalized _

theorem refused_excluded (r : HarvardAURecord) (h : r.harvardSection.isRefused = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, isExcludedFromIndex, h]

theorem inTextOnly_excluded (r : HarvardAURecord) (h : r.inTextOnly = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, isExcludedFromIndex, h]

theorem secondaryOnly_excluded (r : HarvardAURecord) (h : r.secondaryOnly = true) :
    includeInBibliography r = false := by
  simp [includeInBibliography, isExcludedFromIndex, h]

theorem refused_format_empty (r : HarvardAURecord) (suf : Option Char)
    (h : r.harvardSection.isRefused = true) :
    formatReferenceSegments r suf = [] := by
  simp [formatReferenceSegments, h]

theorem refused_yields_refused (doc : HarvardAUDocument) (r : HarvardAURecord)
    (hMem : r ∈ doc.records) (hRef : r.harvardSection.isRefused = true) :
    (planDocument doc).verdict = .refused := by
  unfold planDocument Audit.computeVerdict
  have hAny : doc.records.any (fun x => x.harvardSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_clusters_empty (doc : HarvardAUDocument) (r : HarvardAURecord)
    (hMem : r ∈ doc.records) (hRef : r.harvardSection.isRefused = true) :
    (planDocument doc).renderedClusters = [] := by
  unfold planDocument
  have hAny : doc.records.any (fun x => x.harvardSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_bib_empty (doc : HarvardAUDocument) (r : HarvardAURecord)
    (hMem : r ∈ doc.records) (hRef : r.harvardSection.isRefused = true) :
    (planDocument doc).bibliography = [] := by
  unfold planDocument
  have hAny : doc.records.any (fun x => x.harvardSection.isRefused) = true := by
    rw [List.any_eq_true]
    exact ⟨r, hMem, hRef⟩
  simp [hAny]

theorem refused_emits_diagnostic (r : HarvardAURecord) (h : r.harvardSection.isRefused = true) :
    ∃ d ∈ Audit.diagnoseRecord r,
      d.severity = .error ∧ d.code = ct "UNSUPPORTED_SECTION" := by
  simp [Audit.diagnoseRecord, Audit.unsupportedDiagnostic, h]

private def synthBook : HarvardAURecord :=
  { id := cleanLit "bk1"
    harvardSection := .unsw_book
    creators := [mkPerson "Harbour" "G."]
    date := .published { year := 2021 }
    title := { tokens :=
      [.plainWord (cleanLit "The"), .plainWord (cleanLit "Coast"), .punct (cleanLit ":"),
       .plainWord (cleanLit "Life"), .plainWord (cleanLit "in"), .properNoun (cleanLit "Sydney")] }
    edition := some (cleanLit "2nd ed.")
    publisher := some (cleanLit "Bayside Press")
    publisherPlace := some (cleanLit "Melbourne") }

private def synthChapter : HarvardAURecord :=
  { id := cleanLit "ch1"
    harvardSection := .unsw_book_chapter
    creators := [mkPerson "Alvarez" "M. R."]
    editors :=
      [mkPerson "Hudson" "W.",
       mkPerson "Bolton" "G."]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (cleanLit "Tidal"), .plainWord (cleanLit "Patterns")] }
    containerTitle := some { text := cleanLit "Coastal Studies: A Reader" }
    publisher := some (cleanLit "Harbour House")
    publisherPlace := some (cleanLit "Sydney")
    locator := some (.numericRange 23 38) }

private def synthJournal4 : HarvardAURecord :=
  { id := cleanLit "jn1"
    harvardSection := .unsw_journal
    creators :=
      [mkPerson "Leeder" "S. R.",
       mkPerson "Patel" "A.",
       mkPerson "Chen" "L.",
       mkPerson "Nolan" "E."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (cleanLit "Estuary"), .plainWord (cleanLit "Health")] }
    containerTitle := some { text := cleanLit "journal of marine ecology" }
    volume := some (cleanLit "14")
    issue := some (cleanLit "2")
    locator := some (.numericRange 253 265)
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jme.2023")
    accessedDate := some { year := 2025, month := some 4, day := some 15 } }

theorem unsw_book_minimal_colon_and_edition :
    (renderReference synthBook none).plainChars =
    joinChars ["Harbour, G 2021, ", "The coast: life in Sydney", ", 2nd edn, Bayside Press, Melbourne."] := rfl

theorem unsw_chapter_natural_editors_and_hyphens :
    (renderReference synthChapter none).plainChars =
    joinChars ["Alvarez, MR 2022, 'Tidal patterns', in W Hudson & G Bolton (eds), ",
        "Coastal studies: a reader", ", Harbour House, Sydney, pp. 23-38."] := rfl

theorem unsw_journal_all_authors_and_doi_omits_accessed :
    (renderReference synthJournal4 none).plainChars =
    joinChars ["Leeder, SR, Patel, A, Chen, L & Nolan, E 2023, 'Estuary health', ",
        "Journal of Marine Ecology", ", vol. 14, no. 2, pp. 253-265, DOI:10.5555/example.jme.2023."] := rfl

theorem unsw_four_author_roman_et_al :
    let doc : HarvardAUDocument :=
      { records := [synthJournal4]
        clusters :=
          [ { id := cleanLit "cl1"
              mode := .parenthetical
              items := [{ recordId := cleanLit "jn1", locator := some (.single 255) }] } ] }
    (planDocument doc).renderedClusters.head?.map (fun rc => rc.content) =
    some [StyledText.plainRun (cleanLit "(Leeder et al. 2023, p. 255)")] := rfl

theorem unsw_secondary_with_primary_and_secondary_locators :
    let prim : HarvardAURecord :=
      { id := cleanLit "p1"
        harvardSection := .unsw_book
        creators := [mkPerson "Gibbs" "G."]
        date := .published { year := 1981 }
        title := { tokens := [.plainWord (cleanLit "Learning")] }
        secondaryOnly := true }
    let sec : HarvardAURecord :=
      { id := cleanLit "s1"
        harvardSection := .unsw_book
        creators :=
          [mkPerson "Bowden" "J.",
           mkPerson "Marton" "F."]
        date := .published { year := 1998 }
        title := { tokens := [.plainWord (cleanLit "University"), .plainWord (cleanLit "learning")] }
        publisher := some (cleanLit "Harbour Press")
        publisherPlace := some (cleanLit "Sydney") }
    let doc : HarvardAUDocument :=
      { records := [prim, sec]
        clusters :=
          [ { id := cleanLit "cl_sec"
              mode := .parenthetical
              items :=
                [ { recordId := cleanLit "p1"
                    primaryLocator := some (.single 39)
                    secondaryOf := some (cleanLit "s1")
                    locator := some (.single 35) } ] } ] }
    (planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars) =
      some (joinChars ["(Gibbs 1981, p. 39, cited in Bowden & Marton 1998, p. 35)"]) ∧
    (planDocument doc).bibliography.map RenderedEntry.recordId = [cleanLit "s1"] := ⟨rfl, rfl⟩

theorem unsw_angle_bracket_encoding :
    (FormatText.encodeAngleBracketsUrl (cleanLit "https://example.org/a<b>c")).chars =
    joinChars ["https://example.org/a%3Cb%3Ec"] := rfl

theorem unsw_first_edition_omitted_and_edited_collection :
    let edBook : HarvardAURecord :=
      { id := cleanLit "eb1"
        harvardSection := .unsw_book
        editors :=
          [mkPerson "Hudson" "W.",
           mkPerson "Bolton" "G."]
        date := .published { year := 1997 }
        title := { tokens := [.plainWord (cleanLit "Creating"), .properNoun (cleanLit "Australia")] }
        edition := some (cleanLit "1st ed.")
        publisher := some (cleanLit "Harbour Press")
        publisherPlace := some (cleanLit "Sydney") }
    (renderReference edBook none).plainChars =
    joinChars ["Hudson, W & Bolton, G (eds) 1997, ", "Creating Australia", ", Harbour Press, Sydney."] := rfl

private def synthDynJournal : HarvardAURecord :=
  { id := cleanLit "jn_dyn"
    harvardSection := .unsw_journal
    creators := [mkPerson "Nolan" "E."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (cleanLit "Tides")] }
    containerTitle := some { text := cleanLit "ocean review" }
    volume := some (cleanLit "4")
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/ex.1")
    accessedDate := some { year := 2025, month := some 4, day := some 15 }
    isDynamicWeb := true }

theorem unsw_dynamic_web_with_doi_keeps_accessed_date :
    (renderReference synthDynJournal none).plainChars =
    joinChars ["Nolan, E 2023, 'Tides', Ocean Review, vol. 4, ",
        "accessed 15 April 2025, DOI:10.5555/ex.1."] := rfl

theorem basis_eq_unsupported_iff_isUnsupported (s : HarvardAUSection) :
    s.basis = .unsupported ↔ s.isUnsupported = true := by
  cases s <;> simp [HarvardAUSection.basis, HarvardAUSection.isUnsupported]

theorem isImplemented_iff_not_isUnsupported (s : HarvardAUSection) :
    s.isImplemented = !s.isUnsupported := by
  cases s <;> rfl

theorem isRefused_eq_isUnsupported (s : HarvardAUSection) :
    s.isRefused = s.isUnsupported := by
  cases s <;> rfl

theorem implemented_has_supported_basis (s : HarvardAUSection)
    (h : s.isImplemented = true) : s.basis ≠ .unsupported := by
  cases s <;> simp_all [HarvardAUSection.isImplemented, HarvardAUSection.basis]

theorem basis_code_nonempty (b : HarvardAUBasis) : b.code.isEmpty = false := by
  cases b <;> rfl

theorem section_parse_code_named (s : HarvardAUSection)
    (h : s.isUnsupported = false) : HarvardAUSection.parse s.code = some s := by
  cases s <;> simp_all [HarvardAUSection.isUnsupported, HarvardAUSection.code, HarvardAUSection.parse]

end CampCite.HarvardAU.Proofs
