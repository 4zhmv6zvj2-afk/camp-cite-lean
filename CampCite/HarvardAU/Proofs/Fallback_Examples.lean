import CampCite.HarvardAU.Plan

namespace CampCite.HarvardAU.Proofs

open CampCite.Core
open CampCite.HarvardAU

private def c (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def ch (parts : List String) : List Char :=
  parts.flatMap String.toList

private def p (sur init : String)
    (hs : isCleanChars sur.toList = true := by decide)
    (hi : isCleanChars init.toList = true := by decide) : Contributor :=
  .person { surname := CleanText.mkClean sur hs, initials := CleanText.mkClean init hi }

private def exConfPub : HarvardAURecord :=
  { id := c "ex_cp", harvardSection := .agps6_conference_published
    creators := [p "Okafor" "C."]
    editors := [p "Tran" "H."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "Energy"), .plainWord (c "Arrays")] }
    containerTitle := some { text := c "proceedings of the pacific engineering conference" }
    publisher := some (c "Engineers Press"), publisherPlace := some (c "Melbourne")
    locator := some (.numericRange 12 20) }

theorem fallback_ex_conference_published :
    (renderReference exConfPub none).plainChars =
    ch ["Okafor, C 2024, 'Wave energy arrays', in H Tran (ed.), ",
        "Proceedings of the Pacific Engineering Conference, Engineers Press, Melbourne, pp. 12-20."] := rfl

private def exDataset : HarvardAURecord :=
  { id := c "ex_ds", harvardSection := .agps6_dataset
    creators := [.organisation { name := c "Marine Data Bureau" }]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Sea"), .plainWord (c "Surface"), .plainWord (c "Temperatures")] }
    version := some (c "2.1")
    archiveId := some (c "Cat. no. 5201.0")
    archive := some (c "Ocean Data Portal")
    doi := some (NormalizedUrl.mkUrl "https://doi.org/10.5555/example.sst.2024") }

theorem fallback_ex_dataset :
    (renderReference exDataset none).plainChars =
    ch ["Marine Data Bureau 2024, Sea surface temperatures, version 2.1, ",
        "Cat. no. 5201.0, dataset, Ocean Data Portal, DOI:10.5555/example.sst.2024."] := by decide

private def exStandard : HarvardAURecord :=
  { id := c "ex_std", harvardSection := .agps6_standard
    creators := [.organisation { name := c "Standards Australia" }]
    date := .published { year := 2020 }
    title := { tokens := [.plainWord (c "Coastal"), .plainWord (c "Structures"), .plainWord (c "Design")] }
    partLabel := some (c "AS/NZS 4997:2020")
    publisher := some (c "Standards Australia"), publisherPlace := some (c "Sydney") }

theorem fallback_ex_standard :
    (renderReference exStandard none).plainChars =
    ch ["Standards Australia 2020, Coastal structures design, ",
        "AS/NZS 4997:2020, Standards Australia, Sydney."] := rfl

private def exOther : HarvardAURecord :=
  { id := c "ex_oth", harvardSection := .agps6_other
    creators := [p "Diaz" "R."]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "Map"), .plainWord (c "Collection")] }
    publisher := some (c "State Cartographic Office"), publisherPlace := some (c "Adelaide") }

theorem fallback_ex_other :
    (renderReference exOther none).plainChars =
    ch ["Diaz, R 2023, Harbour map collection, State Cartographic Office, Adelaide."] := rfl

theorem fallback_ex_other_warning :
    (Audit.diagnoseRecord exOther).any
      (fun d => d.code == ct "GENERIC_FALLBACK_USED" && d.severity == .warning) = true := by decide

private def exPreprintArxiv : HarvardAURecord :=
  { id := c "ex_pre", harvardSection := .apa_preprint
    creators := [p "Kim" "D.", p "Sato" "K."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Shallow"), .plainWord (c "Water"), .plainWord (c "Solvers")] }
    arxivId := some (c "arXiv:2401.12345v2")
    accessedDate := some { year := 2025, month := some 3, day := some 1 } }

theorem fallback_ex_preprint_arxiv :
    (renderReference exPreprintArxiv none).plainChars =
    ch ["Kim, D & Sato, K 2024, 'Shallow water solvers', arXiv, preprint, ",
        "accessed 1 March 2025, <https://arxiv.org/abs/2401.12345v2>."] := by decide

private def exSoftware : HarvardAURecord :=
  { id := c "ex_sw", harvardSection := .apa_software
    creators := [.organisation { name := c "TideSim Project" }]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "TideSim")] }
    version := some (c "4.3.1")
    publisher := some (c "TideSim Foundation"), publisherPlace := some (c "Hobart") }

theorem fallback_ex_software :
    (renderReference exSoftware none).plainChars =
    ch ["TideSim Project 2024, TideSim, version 4.3.1 [Computer software], ",
        "TideSim Foundation, Hobart."] := rfl

private def exMobileApp : HarvardAURecord :=
  { id := c "ex_app", harvardSection := .apa_mobile_app
    creators := [.organisation { name := c "Harbour Safety Labs" }]
    date := .published { year := 2024 }
    title := { tokens := [.properNoun (c "TideTrack")] }
    version := some (c "2.0")
    url := some (NormalizedUrl.mkUrl "https://example.org/apps/tidetrack")
    accessedDate := some { year := 2025, month := some 2, day := some 10 } }

theorem fallback_ex_mobile_app :
    (renderReference exMobileApp none).plainChars =
    ch ["Harbour Safety Labs 2024, TideTrack, version 2.0 [Mobile app], ",
        "accessed 10 February 2025, <https://example.org/apps/tidetrack>."] := by decide

private def exCaseAU : HarvardAURecord :=
  { id := c "ex_case", harvardSection := .aglc_case
    title := { tokens := [.properNoun (c "Harbour"), .plainWord (c "v"), .properNoun (c "Bayside"), .plainWord (c "(No 2)")] }
    legalCitation := some (c "(1992) 175 CLR 1")
    court := some (c "High Court of Australia")
    date := .published { year := 1992 } }

theorem fallback_ex_case_au_and_intext :
    let doc : HarvardAUDocument :=
      { records := [exCaseAU]
        clusters := [{ id := c "cl_c", mode := .parenthetical, items := [{ recordId := c "ex_case" }] }] }
    (renderReference exCaseAU none).plainChars =
      ch ["Harbour v Bayside (No 2) (1992) 175 CLR 1."] ∧
    ((planDocument doc).renderedClusters.head?.map (fun rc => rc.content.plainChars)) =
      some (ch ["(Harbour v Bayside (No 2) 1992)"]) := ⟨rfl, rfl⟩

private def exLegAU : HarvardAURecord :=
  { id := c "ex_leg_cth", harvardSection := .aglc_legislation
    title := { tokens := [.properNoun (c "Coastal"), .properNoun (c "Protection"), .properNoun (c "Act"), .plainWord (c "1988")] }
    jurisdiction := some (c "AU")
    date := .published { year := 1988 } }

private def exLegNSW : HarvardAURecord :=
  { id := c "ex_leg_nsw", harvardSection := .aglc_legislation
    title := { tokens := [.properNoun (c "Marine"), .properNoun (c "Safety"), .properNoun (c "Act")] }
    jurisdiction := some (c "NSW")
    date := .published { year := 1998 } }

theorem fallback_ex_legislation_au_cth_and_nsw :
    let doc : HarvardAUDocument :=
      { records := [exLegAU, exLegNSW]
        clusters :=
          [ { id := c "cl_cth", mode := .parenthetical,
              items := [{ recordId := c "ex_leg_cth", locator := some (.statute (c "s. 13")) }] },
            { id := c "cl_nsw", mode := .parenthetical,
              items := [{ recordId := c "ex_leg_nsw" }] } ] }
    (renderReference exLegAU none).plainChars = ch ["Coastal Protection Act 1988 (Cth)."] ∧
    (renderReference exLegNSW none).plainChars = ch ["Marine Safety Act 1998 (NSW)."] ∧
    ((planDocument doc).renderedClusters.map (fun rc => rc.content.plainChars)) =
      [ch ["(Coastal Protection Act 1988 (Cth), s. 13)"],
       ch ["(Marine Safety Act 1998 (NSW))"]] := ⟨rfl, rfl, rfl⟩

private def mkCaseCit (idStr cit courtStr : String) (yr : Nat)
    (hi : isCleanChars idStr.toList = true := by decide)
    (hc : isCleanChars cit.toList = true := by decide)
    (hct : isCleanChars courtStr.toList = true := by decide) : HarvardAURecord :=
  { id := CleanText.mkClean idStr hi, harvardSection := .aglc_case
    title := { tokens := [.properNoun (c "Harbour"), .plainWord (c "v"), .properNoun (c "Bayside")] }
    legalCitation := some (CleanText.mkClean cit hc)
    court := some (CleanText.mkClean courtStr hct)
    date := .published { year := yr } }

theorem fallback_ex_case_au_authorised_series_and_neutral_omit_court :
    (renderReference (mkCaseCit "c_qd" "[2004] 1 Qd R 82" "Supreme Court of Queensland" 2004) none).plainChars =
      ch ["Harbour v Bayside [2004] 1 Qd R 82."] ∧
    (renderReference (mkCaseCit "c_sa" "(2014) 119 SASR 71" "Supreme Court of South Australia" 2014) none).plainChars =
      ch ["Harbour v Bayside (2014) 119 SASR 71."] ∧
    (renderReference (mkCaseCit "c_nt" "(2013) 33 NTLR 65" "Supreme Court of the Northern Territory" 2013) none).plainChars =
      ch ["Harbour v Bayside (2013) 33 NTLR 65."] ∧
    (renderReference (mkCaseCit "c_tas" "(2010) 20 Tas R 12" "Supreme Court of Tasmania" 2010) none).plainChars =
      ch ["Harbour v Bayside (2010) 20 Tas R 12."] ∧
    (renderReference (mkCaseCit "c_wa" "(2000) 23 WAR 254" "Supreme Court of Western Australia" 2000) none).plainChars =
      ch ["Harbour v Bayside (2000) 23 WAR 254."] ∧
    (renderReference (mkCaseCit "c_act" "(2012) 6 ACTLR 14" "Supreme Court of the ACT" 2012) none).plainChars =
      ch ["Harbour v Bayside (2012) 6 ACTLR 14."] ∧
    (renderReference (mkCaseCit "c_sr" "(1950) 50 SR (NSW) 40" "Supreme Court of New South Wales" 1950) none).plainChars =
      ch ["Harbour v Bayside (1950) 50 SR (NSW) 40."] ∧
    (renderReference (mkCaseCit "c_fam" "[2018] FamCA 42" "Family Court of Australia" 2018) none).plainChars =
      ch ["Harbour v Bayside [2018] FamCA 42."] ∧
    (renderReference (mkCaseCit "c_cca" "[2019] NSWCCA 15" "NSW Court of Criminal Appeal" 2019) none).plainChars =
      ch ["Harbour v Bayside [2019] NSWCCA 15."] ∧
    (renderReference (mkCaseCit "c_tascc" "[2009] TASCC 80" "Supreme Court of Tasmania" 2009) none).plainChars =
      ch ["Harbour v Bayside [2009] TASCC 80."] := by decide

theorem fallback_ex_legislation_au_pinpoint_space_no_comma :
    (renderReference { exLegAU with legalCitation := some (c "pt 3A div 2") } none).plainChars =
      ch ["Coastal Protection Act 1988 (Cth) pt 3A div 2."] ∧
    (renderReference { exLegNSW with legalCitation := some (c "s 55") } none).plainChars =
      ch ["Marine Safety Act 1998 (NSW) s 55."] := ⟨rfl, rfl⟩

private def exConfPubLocFallback : HarvardAURecord :=
  { id := c "ex_cp_loc", harvardSection := .agps6_conference_published
    creators := [p "Okafor" "C."]
    date := .published { year := 2024 }
    title := { tokens := [.plainWord (c "Wave"), .plainWord (c "Energy"), .plainWord (c "Arrays")] }
    containerTitle := some { text := c "pacific engineering symposium" }
    conferenceLocation := some (c "Hobart")
    url := some (NormalizedUrl.mkUrl "https://example.org/conf/wave-energy")
    accessedDate := some { year := 2025, month := some 3, day := some 4 } }

theorem fallback_ex_conference_published_location_fallback :
    (renderReference exConfPubLocFallback none).plainChars =
    ch ["Okafor, C 2024, 'Wave energy arrays', in Pacific Engineering Symposium, ",
        "Hobart, accessed 4 March 2025, <https://example.org/conf/wave-energy>."] := by decide

private def exOtherBrochure : HarvardAURecord :=
  { id := c "ex_oth_b", harvardSection := .agps6_other
    creators := [.organisation { name := c "Department of Coastal Planning" }]
    date := .published { year := 2023 }
    title := { tokens := [.plainWord (c "Harbour"), .plainWord (c "Guide")] }
    genre := some (c "printed brochure")
    publisher := some (c "Coastal Government"), publisherPlace := some (c "Canberra") }

theorem fallback_ex_other_with_genre_and_warning :
    (renderReference exOtherBrochure none).plainChars =
      ch ["Department of Coastal Planning 2023, Harbour guide, printed brochure, ",
          "Coastal Government, Canberra."] ∧
    (Audit.diagnoseRecord exOtherBrochure).any
      (fun d => d.code == ct "GENERIC_FALLBACK_USED" && d.severity == .warning) = true := by decide

private def exMobileAppStore : HarvardAURecord :=
  { id := c "ex_app_store", harvardSection := .apa_mobile_app
    creators := [.organisation { name := c "Harbour Safety Labs" }]
    date := .published { year := 2025 }
    title := { tokens := [.properNoun (c "TideTrack")] }
    version := some (c "9.1.2")
    containerTitle := some { text := c "App Store" }
    url := some (NormalizedUrl.mkUrl "https://example.org/apps/tidetrack")
    accessedDate := some { year := 2025, month := some 4, day := some 1 } }

theorem fallback_ex_mobile_app_store_fallback :
    (renderReference exMobileAppStore none).plainChars =
    ch ["Harbour Safety Labs 2025, TideTrack, version 9.1.2 [Mobile app], ",
        "App Store, accessed 1 April 2025, <https://example.org/apps/tidetrack>."] := by decide

end CampCite.HarvardAU.Proofs
