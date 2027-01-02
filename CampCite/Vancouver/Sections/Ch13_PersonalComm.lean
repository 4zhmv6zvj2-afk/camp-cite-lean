import CampCite.Core
import CampCite.Vancouver.Section

namespace CampCite.Vancouver.Sections.Ch13_PersonalComm

open CampCite.Core

/-- NLM Citing Medicine 2nd ed. Ch. 13: unpublished personal communications appear in-text only, never in the reference list. -/
def formatPersonalComm (_ : VancouverRecord) : CleanText :=
  CleanText.empty

def diagnosePersonalComm (r : VancouverRecord) : List Diagnostic :=
  if r.creators.isEmpty then
    [missingDiag "MISSING_CREATOR" "Personal communication record requires at least one communicator." r.id]
  else []

end CampCite.Vancouver.Sections.Ch13_PersonalComm
