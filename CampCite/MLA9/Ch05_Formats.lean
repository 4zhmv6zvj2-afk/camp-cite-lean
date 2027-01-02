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
    let parts := ([cleanOptText r.institution, cleanOptText r.genre]).filterMap id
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

private def reqTitle (cond : Bool) (msg : String) (id : RecordId)
    (hm : isCleanChars msg.toList = true := by decide) : List Diagnostic :=
  if cond then [missingDiag "MISSING_TITLE" msg id .error (by decide) hm] else []

private def reqContainer (r : MLARecord) (msg : String)
    (hm : isCleanChars msg.toList = true := by decide) : List Diagnostic :=
  if Core.FormatNormalize.isMissingContainer r.containerTitle then
    [missingDiag "MISSING_CONTAINER_TITLE" msg r.id .error (by decide) hm]
  else []

/-- Section-specific missing-field diagnostics. -/
def diagnoseSection (r : MLARecord) : List Diagnostic :=
  match r.mlaSection with
  | .explicitlyUnsupported _ => []
  | .ch05_100_book =>
    reqTitle r.title.isEmpty "Required book title is missing." r.id
  | .ch05_100_chapter =>
    reqTitle r.title.isEmpty "Required chapter or essay title is missing." r.id ++
    reqContainer r "Required book/anthology container title is missing."
  | .ch05_100_journal | .ch05_100_magazine | .ch05_100_newspaper =>
    reqTitle r.title.isEmpty "Required article title is missing." r.id ++
    reqContainer r "Required periodical title is missing."
  | .ch05_100_webpage =>
    reqTitle (r.title.isEmpty && Core.FormatNormalize.isMissingContainer r.containerTitle)
      "Required webpage or website title is missing." r.id ++
    (if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Webpage citation requires a URL or DOI." r.id] else [])
  | .ch05_100_social =>
    reqTitle r.title.isEmpty "Required social media post title or description is missing." r.id ++
    reqContainer r "Required social media platform container title is missing."
  | .ch05_100_thesis =>
    reqTitle r.title.isEmpty "Required dissertation or thesis title is missing." r.id
  | .ch05_100_film_tv | .ch05_100_audio_video | .ch05_100_gov_legal | .ch05_2_template =>
    reqTitle r.title.isEmpty "Required source title is missing." r.id
  | .ch05_100_interview_comm =>
    reqTitle (r.title.isEmpty && r.genre.isNone && r.creators.isEmpty)
      "Interview or communication requires an author, title, or description." r.id
  | .mla_ai =>
    reqTitle (r.title.isEmpty && r.genre.isNone)
      "Generative AI citation requires a prompt or description as Title of Source." r.id ++
    reqContainer r "Generative AI citation requires the AI tool name as Container Title."

end CampCite.MLA9.Ch05_Formats
