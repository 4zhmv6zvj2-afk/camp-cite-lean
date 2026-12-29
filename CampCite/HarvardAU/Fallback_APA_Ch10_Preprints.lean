import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.Fallback_APA_Ch10_Preprints

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

private def arxivPrefixes : List (List Char) :=
  ["https://www.arxiv.org/abs/", "https://export.arxiv.org/abs/", "https://arxiv.org/abs/",
   "http://www.arxiv.org/abs/", "http://export.arxiv.org/abs/", "http://arxiv.org/abs/",
   "https://www.arxiv.org/pdf/", "https://export.arxiv.org/pdf/", "https://arxiv.org/pdf/",
   "http://www.arxiv.org/pdf/", "http://export.arxiv.org/pdf/", "http://arxiv.org/pdf/",
   "https://www.arxiv.org/html/", "https://export.arxiv.org/html/", "https://arxiv.org/html/",
   "http://www.arxiv.org/html/", "http://export.arxiv.org/html/", "http://arxiv.org/html/",
   "arxiv:", "arxiv "].map String.toList

private def stripArxivPrefixChars (cs : List Char) : List Char :=
  let low := cs.map Title.asciiToLower
  match arxivPrefixes.find? (fun p => listHasPrefix low p) with
  | some p => (cs.drop p.length).dropWhile isUnicodeWhitespace
  | none => cs

private def stripTrailingPdf (cs : List Char) : List Char :=
  let noSlash := (cs.reverse.dropWhile (fun c => c == '/')).reverse
  let revLow := noSlash.reverse.map Title.asciiToLower
  if listHasPrefix revLow "fdp.".toList then
    (noSlash.reverse.drop 4).reverse
  else noSlash

private def isOptionalVersionTail : List Char → Bool
  | [] => true
  | 'v' :: ds | 'V' :: ds => !ds.isEmpty && ds.length <= 4 && ds.all isAsciiDigit
  | _ => false

private def isModernArxiv (cs : List Char) : Bool :=
  let (d1, rest1) := cs.span isAsciiDigit
  match rest1 with
  | '.' :: rest2 =>
    let (d2, tail) := rest2.span isAsciiDigit
    d1.length == 4 && (d2.length == 4 || d2.length == 5) && isOptionalVersionTail tail
  | _ => false

private def isCategoryToken (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length <= 32 && cs.all (fun c => isAsciiAlpha c || c == '-')

private def isLegacyArxiv (cs : List Char) : Bool :=
  match cs.span (fun c => c != '/') with
  | (cat, '/' :: rest) =>
    let catOk := match cat.span (fun c => c != '.') with
      | (a, '.' :: b) => isCategoryToken a && isCategoryToken b
      | (a, _) => isCategoryToken a
    let (d, tail) := rest.span isAsciiDigit
    catOk && d.length == 7 && isOptionalVersionTail tail
  | _ => false

def normalizeArxivIdUNSW (raw : CleanText) : Option CleanText :=
  let t := Title.trimCollapseClean raw
  let stripped := (stripArxivPrefixChars t.chars).takeWhile (fun c => c != '?' && c != '#')
  let body := stripTrailingPdf stripped
  if isModernArxiv body || isLegacyArxiv body then
    CleanText.ofChars? (body.map Title.asciiToLower)
  else none

def formatPreprint (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let normArxiv := r.arxivId.bind normalizeArxivIdUNSW
  let repoOpt :=
    (r.archive.orElse fun _ =>
      (r.containerTitle.map ContainerTitle.text).orElse fun _ =>
        r.publisher.orElse fun _ =>
          r.institution.orElse fun _ =>
            normArxiv.map (fun _ => ct "arXiv")).bind fun repo =>
      let t := stripStrayTrailingPeriod repo
      if t.isEmpty then none else some t
  let s2 := addCommaItalic s1 repoOpt
  let s3 := addCommaPlain s2 (some (ct "preprint"))
  if r.doi.isSome || r.url.isSome then
    finishEntry s3 r
  else
    match normArxiv with
    | some aid =>
      let accessedOpt := r.accessedDate.bind fun d =>
        if d.isValid then some (formatAccessedDateAU d) else none
      let s4 := match accessedOpt with
        | some acc => addCommaPlain s3 (some (CleanText.append (ct "accessed ") acc))
        | none => s3
      let s5 := addCommaPlain s4 (some (CleanText.concat [ct "<https://arxiv.org/abs/", aid, ct ">"]))
      ensureTerminalPeriod s5
    | none => ensureTerminalPeriod s3

def diagnosePreprint (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required preprint title is missing." r.id]
  else []

end CampCite.HarvardAU.Fallback_APA_Ch10_Preprints
