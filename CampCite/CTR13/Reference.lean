import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon
import CampCite.CTR13.Sections.G01_Books
import CampCite.CTR13.Sections.G02_Periodicals
import CampCite.CTR13.Sections.G03_Conferences
import CampCite.CTR13.Sections.G04_Theses
import CampCite.CTR13.Sections.G05_Reviews
import CampCite.CTR13.Sections.G06_Interviews
import CampCite.CTR13.Sections.G07a_Lectures_VLE
import CampCite.CTR13.Sections.G07b_MOOCs_Boards
import CampCite.CTR13.Sections.G08_Repositories
import CampCite.CTR13.Sections.G09_Reports
import CampCite.CTR13.Sections.G10a_Parliament_Statutes
import CampCite.CTR13.Sections.G10b_Cases_Reports
import CampCite.CTR13.Sections.G11_EU_Legal
import CampCite.CTR13.Sections.G12_UN_Resolutions
import CampCite.CTR13.Sections.G13_Treaties
import CampCite.CTR13.Sections.G14_ICJ_Cases
import CampCite.CTR13.Sections.G15_USLegal
import CampCite.CTR13.Sections.G16_Protocols_Guidelines
import CampCite.CTR13.Sections.G17_Scientific_Technical
import CampCite.CTR13.Sections.G18_Maps
import CampCite.CTR13.Sections.G19a_Art_Images
import CampCite.CTR13.Sections.G19b_Figures_Photos_Media
import CampCite.CTR13.Sections.G19c_Design_Visual
import CampCite.CTR13.Sections.G20_Performances
import CampCite.CTR13.Sections.G21_Audio
import CampCite.CTR13.Sections.G22a_Films_TV
import CampCite.CTR13.Sections.G22b_OnlineVideo_Broadcast
import CampCite.CTR13.Sections.G23_Software_Games
import CampCite.CTR13.Sections.G24_Websites_Blogs_Wikis
import CampCite.CTR13.Sections.G25_Public_Comms
import CampCite.CTR13.Sections.G26_Social_Media
import CampCite.CTR13.Sections.G27_Genealogy
import CampCite.CTR13.Sections.G28_Archives
import CampCite.CTR13.Sections.G29_Unpublished
import CampCite.CTR13.Sections.G30_Student_Assignments
import CampCite.CTR13.Sections.G31_Confidential
import CampCite.CTR13.Sections.G32_Personal_Comms
import CampCite.CTR13.Sections.G33_AI

namespace CampCite.CTR13

open CampCite.Core

private def dispatchReferenceSegments (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match r.ctrSection with
  | .g01 sub => Sections.G01.format listAll sub r suffix
  | .g02 sub => Sections.G02.format listAll sub r suffix
  | .g03 sub => Sections.G03.format listAll sub r suffix
  | .g04 => Sections.G04.format listAll r suffix
  | .g05 sub => Sections.G05.format listAll sub r suffix
  | .g06 => Sections.G06.format listAll r suffix
  | .g07 sub =>
    match sub with
    | .g7_1 | .g7_2 | .g7_3 | .g7_4 | .g7_5 => Sections.G07a.format listAll sub r suffix
    | _ => Sections.G07b.format listAll sub r suffix
  | .g08 sub => Sections.G08.format listAll sub r suffix
  | .g09 sub => Sections.G09.format listAll sub r suffix
  | .g10 sub =>
    match sub with
    | .g10_10 | .g10_11 | .g10_12 | .g10_13a | .g10_13b | .g10_13c | .g10_14 =>
      Sections.G10b.format listAll sub r suffix
    | _ => Sections.G10a.format listAll sub r suffix
  | .g11 sub => Sections.G11.format listAll sub r suffix
  | .g12 => Sections.G12.format listAll r suffix
  | .g13 => Sections.G13.format listAll r suffix
  | .g14 => Sections.G14.format listAll r suffix
  | .g15 => Sections.G15.format listAll r suffix
  | .g16 => Sections.G16.format listAll r suffix
  | .g17 sub => Sections.G17.format listAll sub r suffix
  | .g18 sub => Sections.G18.format listAll sub r suffix
  | .g19 sub =>
    match sub with
    | .g19_1a | .g19_1b | .g19_2 | .g19_3 | .g19_4 => Sections.G19a.format listAll sub r suffix
    | .g19_5 | .g19_6a | .g19_6b | .g19_6c | .g19_7 | .g19_8
    | .g19_9 | .g19_10 | .g19_11 | .g19_12 | .g19_20 | .g19_21 =>
      Sections.G19b.format listAll sub r suffix
    | _ => Sections.G19c.format listAll sub r suffix
  | .g20 sub => Sections.G20.format listAll sub r suffix
  | .g21 sub => Sections.G21.format listAll sub r suffix
  | .g22 sub =>
    match sub with
    | .g22_3d | .g22_3e | .g22_4 | .g22_5 | .g22_6 | .g22_7 =>
      Sections.G22b.format listAll sub r suffix
    | _ => Sections.G22a.format listAll sub r suffix
  | .g23 sub => Sections.G23.format listAll sub r suffix
  | .g24 sub => Sections.G24.format listAll sub r suffix
  | .g25 sub => Sections.G25.format listAll sub r suffix
  | .g26 sub => Sections.G26.format listAll sub r suffix
  | .g27 sub => Sections.G27.format listAll sub r suffix
  | .g28 sub => Sections.G28.format listAll sub r suffix
  | .g29 => Sections.G29.format listAll r suffix
  | .g30 => Sections.G30.format listAll r suffix
  | .g31 => Sections.G31.format listAll r suffix
  | .g32 => Sections.G32.format listAll r suffix
  | .g33 sub => Sections.G33.format listAll sub r suffix
  | .explicitlyUnsupported _ => []

/-- Optional document policy: append `(Accessed: ...)` after a DOI when `force = true` without duplicating an existing `.accessed` segment. -/
def applyForceAccessedWithDoi (force : Bool) (r : CTRRecord) (segs : List RefSegment) :
    List RefSegment :=
  if !force then segs
  else
    match r.accessedDate with
    | none => segs
    | some acc =>
      let rec go : List RefSegment → List RefSegment
        | [] => []
        | .doi d :: .accessed a :: rest => .doi d :: .accessed a :: go rest
        | .doi d :: rest => .doi d :: .accessed acc :: go rest
        | seg :: rest => seg :: go rest
      go segs

/-- Total hierarchical dispatch over frozen CTRSection groups (no wildcard fallback). -/
def formatReferenceSegments (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (forceAccessedWithDoi : Bool := false) : List RefSegment :=
  if r.ctrSection.isUnsupported then []
  else
    let nr := FormatNormalize.normalizeRecord r
    let segs := FormatCommon.dedupBoundaryDots (dispatchReferenceSegments listAll nr suffix)
    applyForceAccessedWithDoi forceAccessedWithDoi nr segs

def renderReference (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (forceAccessedWithDoi : Bool := false) : StyledText :=
  FormatCommon.renderSegments (formatReferenceSegments listAll r suffix forceAccessedWithDoi)

end CampCite.CTR13
