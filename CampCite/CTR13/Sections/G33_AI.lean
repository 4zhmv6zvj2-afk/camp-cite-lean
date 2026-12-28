import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G32_Personal_Comms

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G33

private def formatThirdPartyAI (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match r.formatTag, r.medium with
    | some t, _ => if t.isEmpty then ct "Digital art" else t
    | none, some m => if m.isEmpty then ct "Digital art" else m
    | none, none => ct "Digital art"
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  availabilitySegments r.doi r.url r.accessedDate true

-- CTR 13th G33.3: standardizes on the citation-order template `with prompt '...'` (PDF p. 148).
private def formatPromptedAI (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultMedium : String) (hDef : isCleanChars defaultMedium.toList = true := by decide) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let med := match r.medium with
    | some m => if m.isEmpty then ct defaultMedium hDef else m
    | none => ct defaultMedium hDef
  let modelSeg : CleanText := match r.description with
    | some model =>
      if model.isEmpty then CleanText.empty
      else CleanText.append (ct " by ") model
    | none => CleanText.empty
  let promptSeg : CleanText :=
    if r.title.isEmpty then CleanText.empty
    else CleanText.concat [ct " with prompt '", r.title.renderSentenceCase, ct "'"]
  let lead := CleanText.concat [ct " AI-generated ", med, modelSeg, promptSeg]
  let dmSeg : CleanText := match dateStatusDayMonth r.date with
    | some dm => CleanText.concat [ct ", ", dm, ct "."]
    | none => ct "."
  formatRefCreators listAll r.creators ++
  [.plain (CleanText.concat [ct " ", yr, lead, dmSeg])] ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G33Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g33_1 => G32.format listAll r suffix
  | .g33_2 => formatThirdPartyAI listAll r suffix
  | .g33_3a => formatPromptedAI listAll r suffix "text" (by decide)
  | .g33_3b => formatPromptedAI listAll r suffix "code" (by decide)
  | .g33_3c => formatPromptedAI listAll r suffix "music" (by decide)
  | .g33_3d => formatPromptedAI listAll r suffix "video" (by decide)
  | .g33_3e => formatPromptedAI listAll r suffix "image" (by decide)

def requireAccessedForDoi : G33Sub → Bool
  | .g33_1 => false
  | _ => true

def diagnose (sub : G33Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g33_1 => G32.diagnose r
  | .g33_2 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required AI-generated work title is missing." r.id]
      else []
    let missUrl :=
      if r.url.isNone && r.doi.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Online AI content (G33.2) should include a URL." r.id .warning]
      else []
    missTitle ++ missUrl
  | .g33_3a | .g33_3b | .g33_3c | .g33_3d | .g33_3e =>
    let missCreator :=
      if r.creators.isEmpty then
        [missingDiag "MISSING_CREATOR" "Prompted AI content (G33.3) requires an AI company name." r.id]
      else []
    let missPrompt :=
      if r.title.isEmpty then
        [missingDiag "MISSING_PROMPT"
          "Prompted AI content (G33.3) should include the prompt text." r.id .warning]
      else []
    let missUrl :=
      if r.url.isNone && r.doi.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Shareable AI content (G33.3) should include a shareable URL." r.id .warning]
      else []
    missCreator ++ missPrompt ++ missUrl

end G33

end CampCite.CTR13.Sections
