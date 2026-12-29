import CampCite.Core
import CampCite.HarvardAU.Section
import CampCite.HarvardAU.FormatText
import CampCite.HarvardAU.FormatDates
import CampCite.HarvardAU.FormatCommon

namespace CampCite.HarvardAU.UNSW_Journals

open CampCite.Core
open CampCite.HarvardAU.FormatText
open CampCite.HarvardAU.FormatDates
open CampCite.HarvardAU.FormatCommon

/-- UNSW Harvard journal article: `Author, I Year, 'Article title', *Journal Title*, vol. X, no. Y, pp. 253-265, DOI:10.xxxx.` -/
def formatJournal (r : HarvardAURecord) (suffix : Option Char) : List UNSWSegment :=
  let yearDisp := formatDateWithSuffix (effectiveBibDate r) suffix
  let (head, hasCreators) := authorYearHead r yearDisp
  let title := renderTitleMinimal r.titlePreserveCase r.title
  let s1 := appendTitleAndYear head r title yearDisp hasCreators false true
  let journalOpt := r.containerTitle.bind fun c =>
    let jt := renderContainerTitleMaximal r.containerPreserveCase c
    if jt.isEmpty then none else some jt
  let s2 := addCommaItalic s1 journalOpt
  let s3 := addCommaPlain s2 ((r.volume.bind cleanVolumeNum?).map (CleanText.append (ct "vol. ")))
  let s4 := addCommaPlain s3 ((r.issue.bind cleanIssueNum?).map (CleanText.append (ct "no. ")))
  let s5 := addCommaPlain s4 r.supplement
  let s6 := match formatOptLocatorUNSW r.locator with
    | some pg => addCommaPlain s5 (some pg)
    | none =>
      addCommaPlain s5 ((r.articleNumber.bind cleanArticleNum?).map (CleanText.append (ct "art. ")))
  finishEntry s6 r

def diagnoseJournal (r : HarvardAURecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required article title is missing." r.id]
    else []
  let dJournal :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_JOURNAL_TITLE" "Required journal title is missing." r.id]
    else []
  dTitle ++ dJournal

end CampCite.HarvardAU.UNSW_Journals
