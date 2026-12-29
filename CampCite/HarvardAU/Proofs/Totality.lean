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

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def synthBook : HarvardAURecord :=
  { id := c "bk1"
    harvardSection := .unsw_book
    creators := [.person { surname := c "Harbour", initials := c "G." }]
    date := .published { year := 2021 }
    title := { tokens :=
      [.plainWord (c "The"), .plainWord (c "Coast"), .punct (c ":"),
       .plainWord (c "Life"), .plainWord (c "in"), .properNoun (c "Sydney")] }
    edition := some (c "2nd ed.")
    publisher := some (c "Bayside Press")
    publisherPlace := some (c "Melbourne") }

private def synthChapter : HarvardAURecord :=
  { id := c "ch1"
    harvardSection := .unsw_book_chapter
    creators := [.person { surname := c "Alvarez", initials := c "M. R." }]
    editors :=
      [.person { surname := c "Hudson", initials := c "W." },
       .person { surname := c "Bolton", initials := c "G." }]
    date := .published { year := 2022 }
    title := { tokens := [.plainWord (c "Tidal"), .plainWord (c "Patterns")] }
    containerTitle := some { text := c "Coastal Studies: A Reader" }
    publisher := some (c "Harbour House")
    publisherPlace := some (c "Sydney")
    locator := some (.numericRange 23 38) }

private def synthJournal4 : HarvardAURecord :=
  { id := c "jn1"
    harvardSection := .unsw_journal
    creators :=
      [.person { surname := c "Leeder", initials := c "S. R." },
       .person { surname := c "Patel", initials := c "A." },
       .person { surname := c "Chen", initials := c "L." },
       .person { surname := c "Nolan", initials := c "E." }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Estuary"), .plainWord (c "Health")] }
    containerTitle := some { text := c "journal of marine ecology" }
    volume := some (c "14")
    issue := some (c "2")
    locator := some (.numericRange 253 265)
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.jme.2023")
    accessedDate := some { year := 2025, month := some 4, day := some 15 } }

theorem unsw_book_minimal_colon_and_edition :
    (renderReference synthBook none).plainChars =
    ch ["Harbour, G 2021, ", "The coast: life in Sydney", ", 2nd edn, Bayside Press, Melbourne."] := rfl

theorem unsw_chapter_natural_editors_and_hyphens :
    (renderReference synthChapter none).plainChars =
    ch ["Alvarez, MR 2022, 'Tidal patterns', in W Hudson & G Bolton (eds), ",
        "Coastal studies: a reader", ", Harbour House, Sydney, pp. 23-38."] := rfl

theorem unsw_journal_all_authors_and_doi_omits_accessed :
    (renderReference synthJournal4 none).plainChars =
    ch ["Leeder, SR, Patel, A, Chen, L & Nolan, E 2023, 'Estuary health', ",
        "Journal of Marine Ecology", ", vol. 14, no. 2, pp. 253-265, DOI:10.5555/example.jme.2023."] := rfl

theorem unsw_four_author_roman_et_al :
    let doc : HarvardAUDocument :=
      { records := [synthJournal4]
        clusters :=
          [ { id := c "cl1"
              mode := .parenthetical
              items := [{ recordId := c "jn1", locator := some (.single 255) }] } ] }
    (planDocument doc).renderedClusters.head?.map (fun rc => rc.content) =
    some [StyledText.plainRun (c "(Leeder et al. 2023, p. 255)")] := rfl

theorem unsw_secondary_with_primary_and_secondary_locators :
    let prim : HarvardAURecord :=
      { id := c "p1"
        harvardSection := .unsw_book
        creators := [.person { surname := c "Gibbs", initials := c "G." }]
        date := .published { year := 1981 }
        title := { tokens := [.plainWord (c "Learning")] }
        secondaryOnly := true }
    let sec : HarvardAURecord :=
      { id := c "s1"
        harvardSection := .unsw_book
        creators :=
          [.person { surname := c "Bowden", initials := c "J." },
           .person { surname := c "Marton", initials := c "F." }]
        date := .published { year := 1998 }
        title := { tokens := [.plainWord (c "University"), .plainWord (c "learning")] }
        publisher := some (c "Harbour Press")
        publisherPlace := some (c "Sydney") }
    let doc : HarvardAUDocument :=
      { records := [prim, sec]
        clusters :=
          [ { id := c "cl_sec"
              mode := .parenthetical
              items :=
                [ { recordId := c "p1"
                    primaryLocator := some (.single 39)
                    secondaryOf := some (c "s1")
                    locator := some (.single 35) } ] } ] }
    (planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars) =
      some (ch ["(Gibbs 1981, p. 39, cited in Bowden & Marton 1998, p. 35)"]) ∧
    (planDocument doc).bibliography.map RenderedEntry.recordId = [c "s1"] := ⟨rfl, rfl⟩

theorem unsw_angle_bracket_encoding :
    (FormatText.encodeAngleBracketsUrl (c "https://example.org/a<b>c")).chars =
    ch ["https://example.org/a%3Cb%3Ec"] := rfl

theorem unsw_first_edition_omitted_and_edited_collection :
    let edBook : HarvardAURecord :=
      { id := c "eb1"
        harvardSection := .unsw_book
        editors :=
          [.person { surname := c "Hudson", initials := c "W." },
           .person { surname := c "Bolton", initials := c "G." }]
        date := .published { year := 1997 }
        title := { tokens := [.plainWord (c "Creating"), .properNoun (c "Australia")] }
        edition := some (c "1st ed.")
        publisher := some (c "Harbour Press")
        publisherPlace := some (c "Sydney") }
    (renderReference edBook none).plainChars =
    ch ["Hudson, W & Bolton, G (eds) 1997, ", "Creating Australia", ", Harbour Press, Sydney."] := rfl

private def synthDynJournal : HarvardAURecord :=
  { id := c "jn_dyn"
    harvardSection := .unsw_journal
    creators := [.person { surname := c "Nolan", initials := c "E." }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Tides")] }
    containerTitle := some { text := c "ocean review" }
    volume := some (c "4")
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/ex.1")
    accessedDate := some { year := 2025, month := some 4, day := some 15 }
    isDynamicWeb := true }

theorem unsw_dynamic_web_with_doi_keeps_accessed_date :
    (renderReference synthDynJournal none).plainChars =
    ch ["Nolan, E 2023, 'Tides', Ocean Review, vol. 4, ",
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
