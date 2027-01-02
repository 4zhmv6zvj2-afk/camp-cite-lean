import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatDates
import CampCite.Vancouver.FormatCommon

namespace CampCite.Vancouver.Sections.Ch22_OnlineBooks

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatOnlineBook (r : VancouverRecord) : CleanText :=
  formatBookCommon r true

def formatOnlineBookChapter (r : VancouverRecord) : CleanText :=
  formatBookChapterCommon r true

def diagnoseOnlineBook (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Online book record requires a non-empty title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online book record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ urlDiag

def diagnoseOnlineBookChapter (r : VancouverRecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty && r.translatedTitle.isNone then
      [missingDiag "MISSING_TITLE" "Online book chapter record requires a non-empty chapter title." r.id]
    else []
  let contDiag :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_CONTAINER_TITLE" "Online book chapter record requires a non-empty book title." r.id]
    else []
  let urlDiag :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "MISSING_URL" "Online book chapter record is missing a URL or DOI." r.id .warning]
    else []
  titleDiag ++ contDiag ++ urlDiag

end CampCite.Vancouver.Sections.Ch22_OnlineBooks
