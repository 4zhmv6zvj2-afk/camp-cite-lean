import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon
import CampCite.HarvardAU.Fallback_AGLC_LegalMatch

namespace CampCite.HarvardAU.UNSW_SocialMedia

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon
open CampCite.HarvardAU.Fallback_AGLC_LegalMatch

def formatSocialMedia (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let postText := renderTitleVerbatim r
  let s1 := appendTitleAndYear head r postText yearDisp hasCreators false true
  let platOpt := ((r.containerTitle.map ContainerTitle.text).orElse (fun _ => r.publisher)).bind fun p =>
    let t := stripStrayTrailingPeriod p
    if t.isEmpty then none else
      let norm :=
        if !t.chars.contains '.' && !t.chars.contains '/' && t.chars.all (fun c => !isAsciiUpper c) then
          capitalizeFirstChar t
        else t
      some norm
  let genreOpt := r.genre.bind fun g =>
    let t := stripStrayTrailingPeriod g
    if t.isEmpty then none else some t
  let platDesc : CleanText :=
    match platOpt, genreOpt with
    | some plat, some g =>
      if containsWordBounded (toLowerAsciiList g.chars) (toLowerAsciiList plat.chars) then g
      else CleanText.concat [plat, ct " ", g]
    | some plat, none => CleanText.append plat (ct " post")
    | none, some g => g
    | none, none => ct "social media post"
  let s2 := addCommaPlain s1 (some platDesc)
  let s3 := addCommaPlain s2 (formatDayMonthFromDateStatus r.date)
  finishEntry s3 r

def diagnoseSocialMedia (r : HarvardAURecord) : List Diagnostic :=
  if r.title.isEmpty then
    [missingDiag "MISSING_TITLE" "Required social media post text or description is missing." r.id]
  else []

end CampCite.HarvardAU.UNSW_SocialMedia
