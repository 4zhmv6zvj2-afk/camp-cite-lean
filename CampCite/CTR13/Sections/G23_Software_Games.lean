import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G23

private def formatVideoGame (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct "Video game"
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

-- CTR 13th G23.2/G23.3: software and mobile app titles use Title Case, unlike most Section G works.
private def formatSoftwareOrApp (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (defaultTag : String) (hDef : isCleanChars defaultTag.toList = true := by decide) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderTitleCase
  let verSeg := parenClause (firstNonEmptyOpt r.edition r.volume)
  let tag := match firstNonEmptyOpt r.formatTag r.medium with
    | some t => t
    | none => ct defaultTag hDef
  head ++ verSeg ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher ++
  availabilitySegments r.doi r.url r.accessedDate true

def format (listAll : Bool) (sub : G23Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g23_1 => formatVideoGame listAll r suffix
  | .g23_2 => formatSoftwareOrApp listAll r suffix "Computer program" (by decide)
  | .g23_3 => formatSoftwareOrApp listAll r suffix "Mobile app" (by decide)

def requireAccessedForDoi (_ : G23Sub) : Bool := true

def diagnose (sub : G23Sub) (r : CTRRecord) : List Diagnostic :=
  let missTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required game, software, or app title is missing." r.id]
    else []
  let missUrl :=
    match sub with
    | .g23_3 =>
      if r.url.isNone && r.doi.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Mobile app (G23.3) should include a URL." r.id .warning]
      else []
    | _ => []
  missTitle ++ missUrl

end G23

end CampCite.CTR13.Sections
