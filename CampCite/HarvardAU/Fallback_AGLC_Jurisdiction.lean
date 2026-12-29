import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_LegalMatch

namespace CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_LegalMatch

private def hasCjkChar (cs : List Char) : Bool :=
  cs.any (fun c => 0x4E00 <= c.toNat && c.toNat <= 0x9FFF)

private def stripParensClean (t : CleanText) : CleanText :=
  let cs := t.chars.dropWhile (fun c => c == '(' || c == ')' || isUnicodeWhitespace c)
  let rev := cs.reverse.dropWhile (fun c => c == '(' || c == ')' || isUnicodeWhitespace c)
  match CleanText.ofChars? rev.reverse with
  | some c => Title.trimCollapseClean c
  | none => CleanText.empty

private def auStateAliases : List (List Char × CleanText) :=
  [ ("nsw", ct "NSW"), ("new south wales", ct "NSW"),
    ("vic", ct "Vic"), ("victoria", ct "Vic"),
    ("qld", ct "Qld"), ("queensland", ct "Qld"),
    ("wa", ct "WA"), ("western australia", ct "WA"),
    ("sa", ct "SA"), ("south australia", ct "SA"),
    ("tas", ct "Tas"), ("tasmania", ct "Tas"),
    ("act", ct "ACT"), ("australian capital territory", ct "ACT"),
    ("nt", ct "NT"), ("northern territory", ct "NT") ].map fun (k, v) => (k.toList, v)

private def nonAuAliases : List (List Char × CleanText) :=
  [ ("uk", ct "UK"), ("u.k.", ct "UK"), ("gb", ct "UK"), ("gbr", ct "UK"),
    ("united kingdom", ct "UK"), ("great britain", ct "UK"), ("england and wales", ct "UK"),
    ("hk", ct "HK"), ("hkg", ct "HK"), ("hong kong", ct "HK"),
    ("hong kong sar", ct "HK"), ("hksar", ct "HK"),
    ("cn", ct "CN"), ("chn", ct "CN"), ("prc", ct "CN"), ("p.r.c.", ct "CN"),
    ("china", ct "CN"), ("people's republic of china", ct "CN"),
    ("us", ct "US"), ("usa", ct "US"), ("u.s.", ct "US"), ("u.s.a.", ct "US"),
    ("united states", ct "US"), ("united states of america", ct "US"),
    ("eu", ct "EU"), ("e.u.", ct "EU"), ("european union", ct "EU") ].map fun (k, v) => (k.toList, v)

private def auFedAliases : List (List Char) :=
  ["au", "aus", "australia", "cth", "commonwealth", "commonwealth of australia"].map String.toList

private def normalizeJurisKey (t : CleanText) : List Char :=
  let noDots := (toLowerAsciiList t.chars).filter (fun c => c != '.')
  match CleanText.ofChars? noDots with
  | some c => (Title.trimCollapseClean c).chars
  | none => []

/-- Resolve jurisdiction for AU-first AGLC4 legislation: `(displayLabel, isAustralian)`. -/
def resolveAuJurisdiction (rawOpt : Option CleanText) : CleanText × Bool :=
  match rawOpt with
  | none => (CleanText.empty, false)
  | some raw =>
    if !(raw.chars.drop 80).isEmpty then (raw, false)
    else
      let cleaned := stripParensClean raw
      if cleaned.isEmpty then (CleanText.empty, false)
      else if !(cleaned.chars.drop 32).isEmpty then (cleaned, false)
      else
        let low := toLowerAsciiList cleaned.chars
        let key := normalizeJurisKey cleaned
        match auStateAliases.find? (fun p => p.1 == low || p.1 == key) with
        | some (_, lbl) => (lbl, true)
        | none =>
          if auFedAliases.contains low || auFedAliases.contains key then (ct "Cth", true)
          else match nonAuAliases.find? (fun p => p.1 == low || p.1 == key) with
            | some (_, lbl) => (lbl, false)
            | none => (cleaned, false)

private def nonAuJurisTokens : List Char → List (List Char)
  | ['U', 'K'] => ["c. ", "ukpga", "uksi", "united kingdom", "(uk)"].map String.toList
  | ['H', 'K'] => ["cap.", "ordinance", "hong kong", "(hk)"].map String.toList
  | ['C', 'N'] => ["people's republic of china", "china", "prc", "order no."].map String.toList
  | ['U', 'S'] => ["u.s.c.", "stat.", "pub. l.", "united states", "u.s."].map String.toList
  | ['E', 'U'] => ["(eu)", "(ec)", "(eec)", "european union", "oj "].map String.toList
  | _ => []

def auJurisdictionIsObvious (displayLabel combined : List Char) : Bool :=
  if displayLabel.isEmpty then true
  else
    let lowComb := toLowerAsciiList combined
    let lowDisp := toLowerAsciiList displayLabel
    let parenForm := '(' :: lowDisp ++ [')']
    if containsSubstr lowComb parenForm then true
    else if lowDisp == "cth".toList then
      containsSubstr lowComb "(cth)".toList || containsSubstr lowComb "commonwealth".toList
    else if ["nsw", "vic", "qld", "wa", "sa", "tas", "act", "nt"].any
        (fun s => lowDisp == s.toList) then
      containsSubstr lowComb parenForm
    else
      let upper := displayLabel.map Title.asciiToUpper
      containsWordBounded lowComb lowDisp ||
      (upper == ['C', 'N'] && hasCjkChar combined) ||
      (nonAuJurisTokens upper).any (fun tok => containsWordBounded lowComb tok)

def legalInTextLabel (r : HarvardAURecord) : CleanText :=
  let fromShort := match r.shortTitle with
    | some st => stripStrayTrailingPeriod (renderTitleMinimal true st)
    | none => CleanText.empty
  if !fromShort.isEmpty then fromShort
  else
    let fromTitle := renderTitleVerbatim r
    if !fromTitle.isEmpty then fromTitle
    else match r.legalCitation with
      | some lc => stripStrayTrailingPeriod lc
      | none => ct "Untitled"

def legalSortYear (r : HarvardAURecord) : Option Nat :=
  let cit := r.legalCitation.getD CleanText.empty
  let title := renderTitleVerbatim r
  match extractEmbeddedYearNat cit.chars with
  | some y => some y
  | none => extractEmbeddedYearNat title.chars

def legalInTextRuns (r : HarvardAURecord) : List UNSWSegment :=
  let label := legalInTextLabel r
  if r.harvardSection == .aglc_legislation then
    let (jurisLbl, isAu) := resolveAuJurisdiction r.jurisdiction
    let displayLabel :=
      if isAu && r.date != .noDate then
        let pubYr := dateBaseText r.date
        if !pubYr.isEmpty && pubYr != ct "n.d." && (extractEmbeddedYear label).isNone &&
           !textContainsYear label.chars pubYr.chars then
          CleanText.concat [label, ct " ", pubYr]
        else label
      else label
    if isAu && !jurisLbl.isEmpty && !auJurisdictionIsObvious jurisLbl.chars displayLabel.chars then
      [.italic displayLabel, .plain (CleanText.concat [ct " (", jurisLbl, ct ")"])]
    else
      [.italic displayLabel]
  else
    [.italic label]

def legalInTextDate (r : HarvardAURecord) (suffix : Option Char) : CleanText :=
  let label := legalInTextLabel r
  let (rawYr, consolidated) : CleanText × Bool :=
    if r.date != .noDate then
      (formatDateWithSuffix r.date suffix, false)
    else
      let cit := r.legalCitation.getD CleanText.empty
      let emb := (extractEmbeddedYear cit).orElse (fun _ => extractEmbeddedYear (renderTitleVerbatim r))
      match emb with
      | some y => (attachEmbeddedSuffix y suffix, false)
      | none =>
        if !cit.isEmpty then
          if suffix.isSome then (formatDateWithSuffix .noDate suffix, true)
          else (CleanText.empty, true)
        else (formatDateWithSuffix .noDate suffix, false)
  if consolidated then rawYr
  else if r.harvardSection == .aglc_legislation && !rawYr.isEmpty && suffix.isNone then
    let (_, isAu) := resolveAuJurisdiction r.jurisdiction
    if textContainsYear label.chars rawYr.chars then CleanText.empty
    else if isAu && r.date != .noDate && rawYr != ct "n.d." then CleanText.empty
    else rawYr
  else rawYr

end CampCite.HarvardAU.Fallback_AGLC_Jurisdiction
