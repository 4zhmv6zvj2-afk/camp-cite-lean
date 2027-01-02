import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.FormatDates

namespace CampCite.MLA9.Ch05_Elements

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.FormatDates

/-- MLA 9th §§5.23–5.30: Element 2 (Title of Source). -/
def effectiveTitleText (r : MLARecord) : CleanText :=
  let rendered := renderTitleCaseMLA r.titlePreserveCase r.title
  if !rendered.isEmpty then rendered
  else if r.mlaSection == .ch05_100_interview_comm then
    match r.genre with
    | some g => g
    | none =>
      if r.containerTitle.isNone && r.publisher.isNone && r.url.isNone && r.doi.isNone then
        ct "Personal interview"
      else CleanText.empty
  else if r.mlaSection == .mla_ai then
    r.genre.getD CleanText.empty
  else CleanText.empty

def isEffectiveDescription (r : MLARecord) : Bool :=
  r.isTitleDescription ||
  (r.title.isEmpty && (r.mlaSection == .ch05_100_interview_comm || r.mlaSection == .mla_ai))

def formatTitleOfSource (r : MLARecord) : List MLASegment :=
  let txt := effectiveTitleText r
  if txt.isEmpty then []
  else if isEffectiveDescription r then
    [.plain (appendPeriodSafe txt)]
  else if isStandaloneWork r then
    appendTerminalPeriodSegs [.italic txt]
  else
    [.plain (quoteWithPeriod txt)]

/-- MLA 9th §5.108: optional original publication year placed right after Title of Source. -/
def formatOriginalDate (dOpt : Option PartialDate) : List MLASegment :=
  match dOpt with
  | none => []
  | some d => [.plain (concatCleanLinear [CleanText.ofNat d.year, ct "."])]

/-- MLA 9th §§5.48–5.50: Element 5 (Version / Edition). -/
def formatVersion (vOpt : Option CleanText) : Option CleanText :=
  vOpt.bind fun v =>
    let trimmed := stripTrailingNoise (Title.trimCollapseClean v)
    if trimmed.isEmpty then none else some trimmed

/-- MLA 9th §§5.51–5.53: Element 6 (Number: `vol. X, no. Y` or generic number). -/
def formatNumber (volOpt issOpt numOpt : Option CleanText) : Option CleanText :=
  let volPart := volOpt.bind fun v =>
    (cleanVolumeNum? v).map fun n => CleanText.append (ct "vol. ") n
  let issPart := issOpt.bind fun i =>
    (cleanIssueNum? i).map fun n => CleanText.append (ct "no. ") n
  let extraPart := numOpt.bind fun n =>
    let trimmed := stripTrailingNoise (Title.trimCollapseClean n)
    if trimmed.isEmpty then none else some trimmed
  let parts := ([volPart, issPart, extraPart]).filterMap id
  if parts.isEmpty then none
  else some (intercalateCleanLinear (ct ", ") parts)

/-- MLA 9th §§5.54–5.67 & §5.111: Element 7 (Publisher; pre-1900 book city optional). -/
def formatPublisher (omitPub : Bool) (pre1900Place : Option CleanText)
    (pubOpt : Option CleanText) : Option CleanText :=
  if omitPub then none
  else
    let cleanPub := pubOpt.bind fun p =>
      let t := stripTrailingNoise (Title.trimCollapseClean p)
      if t.isEmpty then none else some t
    let cleanPlace := pre1900Place.bind fun pl =>
      let t := stripTrailingNoise (Title.trimCollapseClean pl)
      if t.isEmpty then none else some t
    match cleanPlace, cleanPub with
    | some pl, some pub => some (concatCleanLinear [pl, ct ", ", pub])
    | some pl, none => some pl
    | none, some pub => some pub
    | none, none => none

/-- MLA 9th §§5.84–5.99: Element 9 (Location: pages, physical location, DOI preferred over URL). -/
def formatLocation (locOpt : Option Locator) (physOpt : Option CleanText)
    (doiOpt urlOpt : Option NormalizedUrl) : Option CleanText :=
  let pagePart := locOpt.bind fun l =>
    if l.isValid then some (formatLocatorWorksCited l) else none
  let physPart := physOpt.bind fun p =>
    let t := stripTrailingNoise (Title.trimCollapseClean p)
    if t.isEmpty then none else some t
  let onlinePart : Option CleanText :=
    match doiOpt with
    | some d => some (formatDoiMLA d)
    | none => urlOpt.map formatUrlMLA
  let parts := ([pagePart, physPart, onlinePart]).filterMap id
  if parts.isEmpty then none
  else some (intercalateCleanLinear (ct ", ") parts)

/-- MLA 9th §5.112: `Accessed D Mon. YYYY.` emitted only for records with online presence. -/
def formatAccessedElement (r : MLARecord) : Option CleanText :=
  if !hasOnlinePresence r then none
  else
    let accOpt :=
      match r.secondContainer.bind MLAContainer.accessedDate with
      | some d => some d
      | none => r.accessedDate
    accOpt.map formatAccessedMLA

end CampCite.MLA9.Ch05_Elements
