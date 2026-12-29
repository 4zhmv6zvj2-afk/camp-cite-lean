import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_LegalMatch

namespace CampCite.HarvardAU.Fallback_AGLC_Ch02_Cases

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_LegalMatch

private def attachEmbeddedSuffix (y : CleanText) (suffix : Option Char) : CleanText :=
  match suffix with
  | none => y
  | some ch =>
    if h : isCleanChars [ch] = true then CleanText.append y ⟨[ch], h⟩ else y

/-- AGLC4 Ch. 2 / AU-first case law: `*Mabo v Queensland (No 2)* (1992) 175 CLR 1.` -/
def formatCase (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let caseName := renderTitleVerbatim r
  let legalCit := r.legalCitation.getD CleanText.empty
  let s0 : List UNSWSegment :=
    if !caseName.isEmpty then
      let base := [.italic caseName]
      match translatedTitleOpt r with
      | some tt => appendSpaceSegs base [.plain tt]
      | none => base
    else []
  let s1 :=
    if legalCit.isEmpty then s0
    else appendSpaceSegs s0 [.plain legalCit]
  let rawYr : CleanText :=
    if r.date != .noDate then
      formatDateWithSuffix r.date suffix
    else
      match (extractEmbeddedYear legalCit).orElse (fun _ => extractEmbeddedYear caseName) with
      | some y => if suffix.isSome then attachEmbeddedSuffix y suffix else CleanText.empty
      | none =>
        if legalCit.isEmpty || suffix.isSome then formatDateWithSuffix .noDate suffix
        else CleanText.empty
  let finalYr :=
    if !rawYr.isEmpty && suffix.isNone && legalCitationContainsYear legalCit.chars rawYr.chars then
      CleanText.empty
    else rawYr
  let courtTxt := match r.court with
    | some c => if courtIsEncoded c.chars legalCit.chars then CleanText.empty else c
    | none => CleanText.empty
  let parenParts := [courtTxt, finalYr].filter (fun t => !t.isEmpty)
  let s2 :=
    if parenParts.isEmpty then s1
    else
      let inside := intercalateCleanLinear (ct " ") parenParts
      appendSpaceSegs s1 [.plain (CleanText.concat [ct "(", inside, ct ")"])]
  finishEntry s2 r

def diagnoseCase (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_CASE_NAME" "Case law requires a case name or legal citation." r.id]
  else []

end CampCite.HarvardAU.Fallback_AGLC_Ch02_Cases
