import CampCite.Core
import CampCite.IEEE.Section
import CampCite.IEEE.FormatText
import CampCite.IEEE.FormatDates
import CampCite.IEEE.FormatCommon
import CampCite.IEEE.SecIII_Online

namespace CampCite.IEEE.Sections.II_F_Handbooks

open CampCite.Core
open CampCite.IEEE.FormatText
open CampCite.IEEE.FormatDates
open CampCite.IEEE.FormatCommon

def formatHandbook (r : IEEERecord) : List IEEESegment :=
  let volOpt := r.volume.bind cleanVolumeNum? |>.map (CleanText.append (ct "vol. "))
  SecIII_Online.appendOnlineTail (formatManualOrHandbookPrint r volOpt) r

def diagnoseHandbook (r : IEEERecord) : List Diagnostic :=
  let titleDiag :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Handbook record requires a non-empty handbook title." r.id]
    else []
  let pubDiag :=
    if r.publisher.isNone && r.institution.isNone then
      [missingDiag "MISSING_PUBLISHER" "Handbook record is missing a company or publisher name." r.id .warning]
    else []
  titleDiag ++ pubDiag

end CampCite.IEEE.Sections.II_F_Handbooks
