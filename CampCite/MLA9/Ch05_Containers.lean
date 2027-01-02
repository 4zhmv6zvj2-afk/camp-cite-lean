import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText
import CampCite.MLA9.FormatDates
import CampCite.MLA9.Ch05_Authors
import CampCite.MLA9.Ch05_Elements

namespace CampCite.MLA9.Ch05_Containers

open CampCite.Core
open CampCite.MLA9.FormatText
open CampCite.MLA9.FormatDates
open CampCite.MLA9.Ch05_Authors
open CampCite.MLA9.Ch05_Elements

private def mergeContainer1Contributors (r : MLARecord) : List Contributor :=
  let eds := if editorsPromotedToAuthor r then [] else r.editors.map (setRoleIfAuthor .editor)
  let trs := r.translators.map (setRoleIfAuthor .translator)
  eds ++ trs ++ r.otherContributors

def shouldOmitPublisher (r : MLARecord) (cTitleOpt : Option ContainerTitle)
    (pubOpt : Option CleanText) : Bool :=
  if r.mlaSection.isPeriodical then true
  else
    match pubOpt with
    | none => true
    | some pub =>
      isCorporateAuthorSameAsPublisher r pub ||
      (match cTitleOpt with
       | some ctObj => sameOrgEntity ctObj.text pub
       | none => false)

def pre1900BookPlace? (r : MLARecord) : Option CleanText :=
  if r.mlaSection != .ch05_100_book then none
  else
    match publicationYear? r.date with
    | some y => if y < 1900 then r.publisherPlace else none
    | none => none

/-- Lower flat Container 1 fields of `MLARecord` into the unified `MLAContainer`. -/
def buildContainer1 (r : MLARecord) : MLAContainer :=
  let omitPub := shouldOmitPublisher r r.containerTitle r.publisher
  let effPub := formatPublisher omitPub (pre1900BookPlace? r) r.publisher
  { title := r.containerTitle
    titlePreserveCase := r.containerPreserveCase
    contributors := mergeContainer1Contributors r
    version := r.version
    number := r.number
    volume := r.volume
    issue := r.issue
    publisher := effPub
    date := r.date
    location := r.location
    locator := r.locator
    doi := r.doi
    url := r.url
    accessedDate := r.accessedDate }

/-- Unified container pipeline (§§5.31–5.37): Container 1 followed by optional Container 2. -/
def recordContainers (r : MLARecord) : List MLAContainer :=
  let c1 := buildContainer1 r
  match r.secondContainer with
  | some c2 =>
    let omitC2Pub := match c2.title, c2.publisher with
      | some ctObj, some pub => sameOrgEntity ctObj.text pub
      | _, _ => false
    let c2' := if omitC2Pub then { c2 with publisher := none } else c2
    [c1, c2']
  | none => [c1]

/-- Render Elements 3–9 of a single `MLAContainer`, comma-separated and ending with `.`. -/
def formatContainer (c : MLAContainer) : List MLASegment :=
  let titleTxt : Option CleanText :=
    c.title.bind fun ctObj =>
      let t := renderContainerTitleMLA c.titlePreserveCase ctObj
      if t.isEmpty then none else some t
  let hasTitle := titleTxt.isSome
  let contribParts := formatOtherContributors (!hasTitle) c.contributors
  let verPart := formatVersion c.version
  let numPart := formatNumber c.volume c.issue c.number
  let pubPart := c.publisher.bind fun p =>
    let t := stripTrailingNoise (Title.trimCollapseClean p)
    if t.isEmpty then none else some t
  let datePart := formatDateStatusMLA c.date
  let locPart := formatLocation c.locator c.location c.doi c.url
  let plainFields : List CleanText :=
    contribParts ++ ([verPart, numPart, pubPart, datePart, locPart]).filterMap id
  let bodySegs : List MLASegment :=
    match titleTxt, plainFields with
    | none, [] => []
    | some t, [] => [.italic t]
    | none, fs => [.plain (intercalateCleanLinear (ct ", ") fs)]
    | some t, fs =>
      [.italic t, .plain (CleanText.append (ct ", ") (intercalateCleanLinear (ct ", ") fs))]
  appendTerminalPeriodSegs bodySegs

def joinSentenceBlocks : List (List MLASegment) → List MLASegment
  | [] => []
  | [b] => b
  | b :: rest =>
    if b.isEmpty then joinSentenceBlocks rest
    else
      let tail := joinSentenceBlocks rest
      if tail.isEmpty then b
      else b ++ [.plain (ct " ")] ++ tail

def formatContainers (r : MLARecord) : List MLASegment :=
  let rendered := (recordContainers r).map formatContainer |>.filter (fun s => !s.isEmpty)
  joinSentenceBlocks rendered

end CampCite.MLA9.Ch05_Containers
