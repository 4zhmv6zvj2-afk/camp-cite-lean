import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_DataSoftware

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

/-- APA 7th §10.9 data set: `*Title* (ICPSR 36966; Version V1) [Data set]. Repository. DOI/URL` -/
def formatDataset (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let idPart := (match r.archiveId with | some a => some a | none => r.reportNumber).bind nonEmptyField?
  let verPart := r.version.bind formatVersionAPA?
  let parenParts := [idPart, verPart].filterMap id
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let parenSeg : List APASegment :=
        if parenParts.isEmpty then []
        else [.plain (CleanText.concat [ct " (", CleanText.intercalate (ct "; ") parenParts, ct ")"])]
      let brackets := stackedBracketsText r.descriptors r.genre (some (ct "Data set"))
      let brSeg : List APASegment := if brackets.isEmpty then [] else [.plain brackets]
      titleWithSuffixSegs [.italic titleTxt] (transSeg ++ parenSeg ++ brSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let repoOpt := match r.publisher with
    | some p => some p
    | none => match r.archive with | some a => some a | none => r.institution
  let repoPart := publisherSegs r repoOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ repoPart ++ avail

private inductive SoftwareKind where
  | standard
  | aiChat
  | aiTool
  deriving DecidableEq

private def formatSoftwareCommon (r : APARecord) (suffix : Option Char)
    (preserveTitle : Bool) (defaultBracket : CleanText) (kind : SoftwareKind) : List APASegment :=
  let titleTxt := renderTitleSentence (preserveTitle || r.titlePreserveCase) r.title
  let verPart :=
    match kind with
    | .aiTool => r.version.bind cleanVersionBody?
    | .standard | .aiChat => r.version.bind formatVersionAPA?
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let parenSeg : List APASegment := match verPart with
        | some v => [.plain (CleanText.concat [ct " (", v, ct ")"])]
        | none => []
      let brackets := stackedBracketsText r.descriptors r.genre (some defaultBracket)
      let brSeg : List APASegment := if brackets.isEmpty then [] else [.plain brackets]
      titleWithSuffixSegs [.italic titleTxt] (transSeg ++ parenSeg ++ brSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let pubPart : List APASegment :=
    match kind with
    | .aiChat =>
      match r.containerTitle with
      | some c =>
        let modelName := stripTrailingCommasAndCollapseDots c.text
        let soleName := match soleOrgAuthor r with | some o => o.name | none => CleanText.empty
        if !modelName.isEmpty && !isEmptyDelimOnly modelName && !sameEntity soleName modelName then
          [.plain (CleanText.append (ct " ") (appendPeriodSafe modelName))]
        else []
      | none => []
    | .aiTool => []
    | .standard =>
      let pubOpt := match r.publisher with
        | some p => some p
        | none => match r.containerTitle with | some c => some c.text | none => r.institution
      publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ pubPart ++ avail

/-- APA 7th §10.10 computer software (preserves verbatim software title casing). -/
def formatSoftware (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatSoftwareCommon r suffix true (ct "Computer software") .standard

/-- APA 7th §10.10 mobile app (preserves verbatim app title casing). -/
def formatApp (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatSoftwareCommon r suffix true (ct "Mobile app") .standard

/-- APA Style Blog (Sept 9, 2025) specific generative AI chat: full date, sentence case title, model name. -/
def formatAiChat (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatSoftwareCommon r suffix false (ct "Generative AI chat") .aiChat

/-- APA Style Blog (Sept 9, 2025) general generative AI tool / LLM: year, verbatim tool name, omits publisher. -/
def formatAiTool (r : APARecord) (suffix : Option Char) : List APASegment :=
  formatSoftwareCommon r suffix true (ct "Large language model") .aiTool

/-- APA 7th §10.11 tests, scales, and inventories. -/
def formatTestScale (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let idPart := (match r.archiveId with | some a => some a | none => r.reportNumber).bind nonEmptyField?
  let verPart := r.version.bind formatVersionAPA?
  let edPart := r.edition.bind formatEditionAPA?
  let parenParts := [idPart, verPart, edPart].filterMap id
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let trans := translatedTitleText r
      let transSeg : List APASegment := if trans.isEmpty then [] else [.plain trans]
      let parenSeg : List APASegment :=
        if parenParts.isEmpty then []
        else [.plain (CleanText.concat [ct " (", CleanText.intercalate (ct "; ") parenParts, ct ")"])]
      let hasDesc := r.descriptors.any (fun d => (cleanGenre? d).isSome)
      let defaultBr := if hasDesc then none else some (ct "Measurement instrument")
      let brackets := stackedBracketsText r.descriptors r.genre defaultBr
      let brSeg : List APASegment := if brackets.isEmpty then [] else [.plain brackets]
      titleWithSuffixSegs [.italic titleTxt] (transSeg ++ parenSeg ++ brSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let sourceOpt := match r.publisher with
    | some p => some p
    | none => match r.archive with
      | some a => some a
      | none => match r.institution with
        | some inst => some inst
        | none => r.containerTitle.map ContainerTitle.text
  let sourcePart := publisherSegs r sourceOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ sourcePart ++ avail

def diagnose (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required dataset, software, app, test, or AI tool title is missing." r.id]
  else []

end CampCite.APA7.Ch10_DataSoftware
