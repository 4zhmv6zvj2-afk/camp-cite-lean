import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta

namespace CampCite.APA7.Ch10_Periodicals

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

def titleBlock (r : APARecord) (includeTrans : Bool := true) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  if titleTxt.isEmpty then []
  else
    let trParen := if includeTrans then translatorsParenSeg r else []
    let trans := translatedTitleText r
    let brackets := stackedBracketsText r.descriptors r.genre
    let tail := CleanText.concat [trans, brackets]
    let tailSeg : List APASegment := if tail.isEmpty then [] else [.plain tail]
    appendTerminalPeriodSegs ([.plain titleTxt] ++ trParen ++ tailSeg)

def formatJournal (r : APARecord) (suffix : Option Char) : List APASegment :=
  let head := formatAuthorDateHead r suffix (titleBlock r)
  let src := journalSourceBlock r
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let advancePart : List APASegment :=
    match r.date with
    | .advanceOnline _ => [.plain (ct " Advance online publication.")]
    | _ => []
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ srcPart ++ advancePart ++ avail ++ orig

def formatMagazine (r : APARecord) (suffix : Option Char) : List APASegment :=
  let head := formatAuthorDateHead r suffix (titleBlock r false)
  let src := journalSourceBlock r
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ srcPart ++ avail ++ orig

def formatNewspaper (r : APARecord) (suffix : Option Char) : List APASegment :=
  let head := formatAuthorDateHead r suffix (titleBlock r false)
  let hasSerialMeta :=
    r.volume.isSome || r.issue.isSome || r.supplement.isSome || r.articleNumber.isSome
  let src : List APASegment :=
    if hasSerialMeta then journalSourceBlock r
    else
      let paperSeg : List APASegment := match r.containerTitle with
        | some c =>
          let nm := renderContainerTitle r.containerPreserveCase c
          if nm.isEmpty then [] else [.italic nm]
        | none => []
      let pgSeg : List APASegment := match formatJournalLocator none r.locator with
        | some pg =>
          if paperSeg.isEmpty then [.plain pg]
          else [.plain (CleanText.append (ct ", ") pg)]
        | none => []
      let core := paperSeg ++ pgSeg
      if core.isEmpty then [] else appendTerminalPeriodSegs core
  let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ srcPart ++ avail ++ orig

def formatBlog (r : APARecord) (suffix : Option Char) : List APASegment :=
  let head := formatAuthorDateHead r suffix (titleBlock r false)
  let blogName : CleanText :=
    match r.containerTitle with
    | some c => renderContainerTitle r.containerPreserveCase c
    | none => match r.publisher with
      | some p => stripTrailingDotClean p
      | none => CleanText.empty
  let soleName := match soleOrgAuthor r with | some o => o.name | none => CleanText.empty
  let blogSegs : List APASegment :=
    if !blogName.isEmpty && !sameEntity soleName blogName then
      [.plain (ct " ")] ++ appendTerminalPeriodSegs [.italic blogName]
    else []
  let parentSegs : List APASegment :=
    match soleOrgAuthor r |>.bind Organisation.parentName with
    | some par =>
      if sameEntity par soleName || sameEntity par blogName then []
      else [.plain (CleanText.append (ct " ") (appendPeriodSafe par))]
    | none => []
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle false
  head ++ blogSegs ++ parentSegs ++ avail ++ orig

def diagnoseJournal (r : APARecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then [missingDiag "MISSING_TITLE" "Required article title is missing." r.id]
    else []
  let dJournal :=
    if Core.FormatNormalize.isMissingContainer r.containerTitle then
      [missingDiag "MISSING_JOURNAL_TITLE" "Required journal title is missing." r.id]
    else []
  dTitle ++ dJournal

def diagnosePeriodical (r : APARecord) : List Diagnostic :=
  if r.title.isEmpty then [missingDiag "MISSING_TITLE" "Required article title is missing." r.id]
  else []

end CampCite.APA7.Ch10_Periodicals
