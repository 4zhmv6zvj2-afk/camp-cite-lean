import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.FormatDates
import CampCite.MLA9.Ch05_Authors
import CampCite.MLA9.Ch05_Elements
import CampCite.MLA9.Ch05_Containers

namespace CampCite.MLA9.Ch05_Formats

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.FormatDates
open CampCite.MLA9.Ch05_Authors
open CampCite.MLA9.Ch05_Elements
open CampCite.MLA9.Ch05_Containers

private def formatThesisTail (r : MLARecord) : List MLASegment :=
  if r.mlaSection != .ch05_100_thesis then []
  else
    let instPart := r.institution.bind fun i =>
      let t := stripTrailingNoise (Title.trimCollapseClean i)
      if t.isEmpty then none else some t
    let genrePart := r.genre.bind fun g =>
      let t := stripTrailingNoise (Title.trimCollapseClean g)
      if t.isEmpty then none else some t
    let parts := ([instPart, genrePart]).filterMap id
    if parts.isEmpty then []
    else [.plain (appendPeriodSafe (intercalateCleanLinear (ct ", ") parts))]

/-- Assemble a complete MLA 9th Works Cited entry (`useThreeEmDash` applied strictly post-sort). -/
def formatReferenceSegments (useThreeEmDash : Bool) (r : MLARecord) : List MLASegment :=
  if r.mlaSection.isUnsupported then []
  else
    let nr := FormatNormalize.normalizeRecord r
    let authorSegs : List MLASegment :=
      match formatAuthorElement useThreeEmDash nr with
      | some a => [.plain (appendPeriodSafe a)]
      | none => []
    let titleSegs := formatTitleOfSource nr
    let origDateSegs := formatOriginalDate nr.originalDate
    let containerSegs := formatContainers nr
    let thesisSegs := formatThesisTail nr
    let accSegs : List MLASegment :=
      match formatAccessedElement nr with
      | some acc => [.plain acc]
      | none => []
    joinSentenceBlocks [authorSegs, titleSegs, origDateSegs, containerSegs, thesisSegs, accSegs]

def renderReference (useThreeEmDash : Bool) (r : MLARecord) : StyledText :=
  renderSegments (formatReferenceSegments useThreeEmDash r)

/-- Section-specific missing-field diagnostics. -/
def diagnoseSection (r : MLARecord) : List Diagnostic :=
  match r.mlaSection with
  | .explicitlyUnsupported _ => []
  | .ch05_100_book =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required book title is missing." r.id]
    else []
  | .ch05_100_chapter =>
    let d1 := if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required chapter or essay title is missing." r.id] else []
    let d2 := if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required book/anthology container title is missing." r.id] else []
    d1 ++ d2
  | .ch05_100_journal | .ch05_100_magazine | .ch05_100_newspaper =>
    let d1 := if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required article title is missing." r.id] else []
    let d2 := if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required periodical title is missing." r.id] else []
    d1 ++ d2
  | .ch05_100_webpage =>
    let d1 := if r.title.isEmpty && Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_TITLE" "Required webpage or website title is missing." r.id] else []
    let d2 := if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Webpage citation requires a URL or DOI." r.id] else []
    d1 ++ d2
  | .ch05_100_social =>
    let d1 := if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required social media post title or description is missing." r.id] else []
    let d2 := if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Required social media platform container title is missing." r.id] else []
    d1 ++ d2
  | .ch05_100_thesis =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required dissertation or thesis title is missing." r.id]
    else []
  | .ch05_100_film_tv | .ch05_100_audio_video | .ch05_100_gov_legal | .ch05_2_template =>
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required source title is missing." r.id]
    else []
  | .ch05_100_interview_comm =>
    if r.title.isEmpty && r.genre.isNone && r.creators.isEmpty then
      [missingDiag "MISSING_TITLE" "Interview or communication requires an author, title, or description." r.id]
    else []
  | .mla_ai =>
    let d1 := if r.title.isEmpty && r.genre.isNone then
      [missingDiag "MISSING_TITLE" "Generative AI citation requires a prompt or description as Title of Source." r.id] else []
    let d2 := if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Generative AI citation requires the AI tool name as Container Title." r.id] else []
    d1 ++ d2

end CampCite.MLA9.Ch05_Formats
