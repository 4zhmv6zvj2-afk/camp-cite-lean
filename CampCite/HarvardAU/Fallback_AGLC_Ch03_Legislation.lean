import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_LegalMatch
import CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

namespace CampCite.HarvardAU.Fallback_AGLC_Ch03_Legislation

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_LegalMatch
open CampCite.HarvardAU.Fallback_AGLC_Jurisdiction

private def startsWithOpenParenOrBracket (t : CleanText) (includeFullwidth : Bool) : Bool :=
  match t.chars.head? with
  | some '(' | some '[' => true
  | some '（' => includeFullwidth
  | _ => false

/-- AGLC4 Ch. 3 / AU-first legislation: `*Coastal Protection Act 1988* (Cth).` plus UK/HK/CN/US/EU support. -/
def formatLegislation (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let title := renderTitleVerbatim r
  let legalCit := r.legalCitation.getD CleanText.empty
  let (jurisLbl, isAu) := resolveAuJurisdiction r.jurisdiction
  let combined := CleanText.concat [title, ct " ", legalCit]
  let isUsCode := isUsCodeCitation legalCit.chars
  let rawYr : CleanText :=
    if r.date != .noDate then
      formatDateWithSuffix r.date suffix
    else
      match (extractEmbeddedYear title).orElse (fun _ => extractEmbeddedYear legalCit) with
      | some y =>
        if suffix.isSome || isUsCode then attachEmbeddedSuffix y suffix else CleanText.empty
      | none =>
        if legalCit.isEmpty || suffix.isSome then formatDateWithSuffix .noDate suffix
        else CleanText.empty
  let titleHasYr := (extractEmbeddedYear title).isSome
  let baseYr := if r.date != .noDate then dateBaseText r.date else CleanText.empty
  let (head, yr1) : List UNSWSegment × CleanText :=
    if !title.isEmpty then
      let (titleSeg, remYr) :=
        if isAu && !titleHasYr && !baseYr.isEmpty && baseYr != ct "n.d." &&
           !textContainsYear combined.chars baseYr.chars then
          (UNSWSegment.italic (CleanText.concat [title, ct " ", baseYr]),
           if suffix.isSome then rawYr else CleanText.empty)
        else if isAu && titleHasYr && suffix.isNone && !isUsCode then
          (UNSWSegment.italic title, CleanText.empty)
        else (UNSWSegment.italic title, rawYr)
      let withTrans := match translatedTitleOpt r with
        | some tt => appendSpaceSegs [titleSeg] [.plain tt]
        | none => [titleSeg]
      (withTrans, remYr)
    else ([], rawYr)
  let yr2 :=
    if !yr1.isEmpty && suffix.isNone && !isUsCode && textContainsYear combined.chars yr1.chars then
      CleanText.empty
    else yr1
  let showJuris := !jurisLbl.isEmpty && !auJurisdictionIsObvious jurisLbl.chars combined.chars
  let body :=
    if isAu then
      let baseAu :=
        if head.isEmpty then
          let s0 := if legalCit.isEmpty then [] else [.plain legalCit]
          if showJuris then
            appendSpaceSegs s0 [.plain (CleanText.concat [ct "(", jurisLbl, ct ")"])]
          else s0
        else
          let s1 :=
            if showJuris then
              appendSpaceSegs head [.plain (CleanText.concat [ct "(", jurisLbl, ct ")"])]
            else head
          if legalCit.isEmpty then s1
          else if startsWithOpenParenOrBracket legalCit false then
            appendSpaceSegs s1 [.plain legalCit]
          else appendCommaSegs s1 [.plain legalCit]
      if yr2.isEmpty then baseAu
      else appendSpaceSegs baseAu [.plain (CleanText.concat [ct "(", yr2, ct ")"])]
    else
      let s1 :=
        if legalCit.isEmpty then head
        else if !title.isEmpty then
          if startsWithOpenParenOrBracket legalCit true then
            appendSpaceSegs head [.plain legalCit]
          else appendCommaSegs head [.plain legalCit]
        else [.plain legalCit]
      let parenParts :=
        [if showJuris then jurisLbl else CleanText.empty, yr2].filter (fun t => !t.isEmpty)
      if parenParts.isEmpty then s1
      else
        let inside := intercalateCleanLinear (ct " ") parenParts
        appendSpaceSegs s1 [.plain (CleanText.concat [ct "(", inside, ct ")"])]
  finishEntry body r

def diagnoseLegislation (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty && Core.FormatNormalize.isMissingText r.legalCitation then
    [missingDiag "MISSING_LEGISLATION_TITLE" "Legislation requires a title or legal citation." r.id]
  else []

end CampCite.HarvardAU.Fallback_AGLC_Ch03_Legislation
