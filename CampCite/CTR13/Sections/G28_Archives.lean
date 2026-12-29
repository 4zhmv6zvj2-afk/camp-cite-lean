import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatCommon

namespace CampCite.CTR13.Sections

open CampCite.Core
open CampCite.CTR13
open CampCite.CTR13.FormatCommon

namespace G28

private def archiveLocationClause (r : CTRRecord) : List RefSegment :=
  let collParts := commaParts [r.collectionName, r.identifier, r.venue]
  if collParts.isEmpty then []
  else
    let body := CleanText.intercalate (ct ", ") collParts
    [.plain (CleanText.concat [ct " ", body, periodOrEmpty body])]

private def formatIndividualManuscript (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let dm := dateStatusDayMonth r.date
  let leadDateSeg : List RefSegment :=
    if r.creators.isEmpty then
      match dm with
      | some d => [.plain (CleanText.concat [ct " ", d, ct "."])]
      | none => []
    else
      match dm with
      | some d => [.plain (CleanText.concat [ct ", ", d, ct "."])]
      | none => [.plain (periodOrEmpty r.title.renderSentenceCase)]
  head ++ leadDateSeg ++ archiveLocationClause r

-- CTR 13th G28.2: whole manuscript collections omit the date entirely.
private def formatManuscriptCollection (r : CTRRecord) : List RefSegment :=
  let coll := match nonEmpty r.collectionName with
    | some c => some c
    | none => if r.title.isEmpty then none else some r.title.renderSentenceCase
  let parts := commaParts [r.venue, coll]
  if parts.isEmpty then []
  else
    let body := CleanText.intercalate (ct ", ") parts
    [.plain (CleanText.append body (periodOrEmpty body))]

private def formatDigitalManuscript (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let dm := dateStatusDayMonth r.date
  let leadDateSeg : List RefSegment :=
    if r.creators.isEmpty then
      match dm with
      | some d => [.plain (CleanText.concat [ct " ", d, ct "."])]
      | none => []
    else
      match dm with
      | some d => [.plain (CleanText.concat [ct ", ", d, ct "."])]
      | none => [.plain (periodOrEmpty r.title.renderSentenceCase)]
  let collInfo := optPlainClause (r.containerTitle.map ContainerTitle.render)
  let descInfo := optPlainClause r.description
  let idInfo := optPlainClause r.identifier
  let availSeg : List RefSegment :=
    match r.doi, r.url with
    | none, none => serviceAvailableAt r.collectionName false r.accessedDate
    | _, _ => availabilitySegments r.doi r.url r.accessedDate true
  head ++ leadDateSeg ++ collInfo ++ descInfo ++ idInfo ++ availSeg

private def formatMicroform (listAll : Bool) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  let head := italicWorkHead listAll r suffix r.title.renderSentenceCase
  let tag := match firstNonEmptyOpt r.medium r.formatTag with
    | some t => t
    | none => ct "Microform"
  head ++ [.plain (CleanText.concat [ct " [", tag, ct "]."])] ++
  optPlainClause r.publisher ++ archiveLocationClause r

def format (listAll : Bool) (sub : G28Sub) (r : CTRRecord) (suffix : Option Char) :
    List RefSegment :=
  match sub with
  | .g28_1 => formatIndividualManuscript listAll r suffix
  | .g28_2 => formatManuscriptCollection r
  | .g28_3 => formatDigitalManuscript listAll r suffix
  | .g28_4 => formatMicroform listAll r suffix

def requireAccessedForDoi : G28Sub → Bool
  | .g28_3 => true
  | _ => false

def diagnose (sub : G28Sub) (r : CTRRecord) : List Diagnostic :=
  match sub with
  | .g28_1 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required manuscript title is missing." r.id]
      else []
    let missVenue :=
      if isMissingText r.venue then
        [missingDiag "MISSING_VENUE"
          "Individual manuscript (G28.1) should specify repository and location." r.id .warning]
      else []
    missTitle ++ missVenue
  | .g28_2 =>
    let missVenue :=
      if isMissingText r.venue then
        [missingDiag "MISSING_VENUE" "Manuscript collection (G28.2) requires a repository." r.id]
      else []
    let missColl :=
      if isMissingText r.collectionName && r.title.isEmpty then
        [missingDiag "MISSING_COLLECTION" "Manuscript collection (G28.2) requires a collection name." r.id]
      else []
    missVenue ++ missColl
  | .g28_3 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required digital manuscript title is missing." r.id]
      else []
    let missSvc :=
      if isMissingText r.collectionName && r.url.isNone && r.doi.isNone then
        [missingDiag "MISSING_ONLINE_LOCATION"
          "Digital manuscript (G28.3) should specify a digital collection or URL." r.id .warning]
      else []
    missTitle ++ missSvc
  | .g28_4 =>
    let missTitle :=
      if r.title.isEmpty then
        [missingDiag "MISSING_TITLE" "Required microform title is missing." r.id]
      else []
    let missPub :=
      if isMissingText r.publisher && isMissingText r.venue then
        [missingDiag "MISSING_PUBLISHER"
          "Microform manuscript (G28.4) should specify a publisher or repository." r.id .warning]
      else []
    missTitle ++ missPub

end G28

end CampCite.CTR13.Sections
