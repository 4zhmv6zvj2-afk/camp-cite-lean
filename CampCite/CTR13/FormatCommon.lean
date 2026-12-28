import CampCite.Core
import CampCite.CTR13.Section

namespace CampCite.CTR13

open CampCite.Core

inductive RefSegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  | doi (u : NormalizedUrl)
  | url (u : NormalizedUrl)
  | accessed (d : PartialDate)
  deriving DecidableEq, Repr

namespace FormatCommon

def ct (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

def segPlain (s : String) (h : isCleanChars s.toList = true := by decide) : RefSegment :=
  .plain (ct s h)

def segItalic (t : CleanText) : RefSegment :=
  .italic t

def terminalTrailingPunct (segs : List RefSegment) : Option Char :=
  match segs.getLast? with
  | some (.doi _) => none
  | some (.url _) => none
  | some (.accessed _) => some '.'
  | _ => none

def segmentToRuns : RefSegment → List TextRun
  | .plain t => [StyledText.plainRun t]
  | .italic t => [StyledText.italicRun t]
  | .doi u => [StyledText.plainRun (CleanText.append (ct " Available at: ") u.raw)]
  | .url u => [StyledText.plainRun (CleanText.append (ct " Available at: ") u.raw)]
  | .accessed d =>
    [StyledText.plainRun (CleanText.concat [ct " (Accessed: ", d.formatAccessed, ct ")."])]

def renderSegments (segs : List RefSegment) : StyledText :=
  StyledText.normalize (segs.flatMap segmentToRuns)

def roleSuffix (role : ContributorRole) (plural : Bool) : Option CleanText :=
  match role with
  | .author => none
  -- CTR 13th G1.4/G1.6: `(ed.)` has a period, `(eds)` has no period.
  | .editor => some (if plural then ct " (eds)" else ct " (ed.)")
  | .translator => some (if plural then ct " (trans.)" else ct " (trans.)")
  | .compiler => some (if plural then ct " (compilers)" else ct " (compiler)")
  | .illustrator => some (if plural then ct " (illustrators)" else ct " (illustrator)")
  | .narrator => some (if plural then ct " (narrators)" else ct " (narrator)")
  | .custom lbl => some (CleanText.concat [ct " (", lbl, ct ")"])

def leadRoleSuffix (cs : List Contributor) : Option CleanText :=
  match cs with
  | [] => none
  | .person p :: rest => roleSuffix p.role (!rest.isEmpty)
  | .organisation _ :: _ => none

def joinNamesAnd (names : List CleanText) : CleanText :=
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, ct " and ", b]
  | a :: rest =>
    let rec go (prev : CleanText) : List CleanText → CleanText
      | [] => prev
      | [last] => CleanText.concat [prev, ct " and ", last]
      | mid :: more => go (CleanText.concat [prev, ct ", ", mid]) more
    go a rest

def endsWithTerminalPunct (cs : List Char) : Bool :=
  match cs.getLast? with
  | some '.' | some '?' | some '!' => true
  | _ => false

def hasDistinctPersonRoles : List Contributor → Bool
  | [] | [_] => false
  | .person p :: rest =>
    rest.any fun c => match c with
      | .person q => q.role != p.role
      | .organisation _ => false
  | .organisation _ :: _ => false

def personRefNameWithOwnRole (p : Person) : CleanText :=
  let base := personRefName p
  match roleSuffix p.role false with
  | none => base
  | some suf => CleanText.append base suf

def formatRefCreators (listAll : Bool) (cs : List Contributor) : List RefSegment :=
  if hasDistinctPersonRoles cs then
    let names := cs.map fun c => match c with
      | .person p => personRefNameWithOwnRole p
      | .organisation o => o.name
    [.plain (joinNamesAnd names)]
  else
    match cs with
    | [] => []
    | [c] =>
      let base := contributorRefName c
      match leadRoleSuffix cs with
      | none => [.plain base]
      | some suf => [.plain (CleanText.append base suf)]
    | [c1, c2] =>
      let joined := joinNamesAnd [contributorRefName c1, contributorRefName c2]
      match leadRoleSuffix cs with
      | none => [.plain joined]
      | some suf => [.plain (CleanText.append joined suf)]
    | [c1, c2, c3] =>
      let joined := joinNamesAnd [contributorRefName c1, contributorRefName c2, contributorRefName c3]
      match leadRoleSuffix cs with
      | none => [.plain joined]
      | some suf => [.plain (CleanText.append joined suf)]
    | c1 :: c2 :: c3 :: c4 :: more =>
      if listAll then
        let allNames := (c1 :: c2 :: c3 :: c4 :: more).map contributorRefName
        let joined := joinNamesAnd allNames
        match leadRoleSuffix cs with
        | none => [.plain joined]
        | some suf => [.plain (CleanText.append joined suf)]
      else
        let lead := contributorRefName c1
        let baseSegs : List RefSegment := [.plain (CleanText.append lead (ct " ")), .italic (ct "et al.")]
        match leadRoleSuffix cs with
        | none => baseSegs
        | some suf => baseSegs ++ [.plain suf]

def formatInBookEditors (es : List Contributor) : Option CleanText :=
  match es with
  | [] => none
  | _ =>
    let names := es.map fun c =>
      match c with
      | .person p => personInitialsFirst p
      | .organisation o => o.name
    let joined := joinNamesAnd names
    let plural := es.length > 1
    let suf := match es with
      | .person p :: _ =>
        match roleSuffix p.role plural with
        | some s => s
        | none => if plural then ct " (eds)" else ct " (ed.)"
      | _ => if plural then ct " (eds)" else ct " (ed.)"
    some (CleanText.append joined suf)

def formatInTextCreators (withLeadInitial : Bool) (cs : List Contributor) : List RefSegment :=
  match cs with
  | [] => []
  | [c] => [.plain (contributorInTextName withLeadInitial c)]
  | [c1, c2] =>
    [.plain (joinNamesAnd [contributorInTextName withLeadInitial c1, contributorInTextName false c2])]
  | [c1, c2, c3] =>
    [.plain (joinNamesAnd
      [contributorInTextName withLeadInitial c1,
       contributorInTextName false c2,
       contributorInTextName false c3])]
  | c1 :: _ :: _ :: _ :: _ =>
    [.plain (CleanText.append (contributorInTextName withLeadInitial c1) (ct " ")),
     .italic (ct "et al.")]

def yearParen (ds : DateStatus) (suffix : Option Char) : CleanText :=
  CleanText.concat [ct "(", ds.withSuffix suffix, ct ")"]

def availabilitySegments (doi : Option NormalizedUrl) (url : Option NormalizedUrl)
    (accessed : Option PartialDate) (forceAccessedWithDoi : Bool) : List RefSegment :=
  match doi with
  | some d =>
    if forceAccessedWithDoi then
      match accessed with
      | some acc => [.doi d, .accessed acc]
      | none => [.doi d]
    else
      [.doi d]
  | none =>
    match url with
    | some u =>
      match accessed with
      | some acc => [.url u, .accessed acc]
      | none => [.url u]
    | none => []

def nonEmpty (v : Option CleanText) : Option CleanText :=
  match v with
  | some t => if t.isEmpty then none else some t
  | none => none

def firstNonEmptyOpt (a b : Option CleanText) : Option CleanText :=
  match a with
  | some t => if t.isEmpty then b else some t
  | none => b

def optSentence (prefixTxt : String) (h : isCleanChars prefixTxt.toList = true := by decide)
    (v : Option CleanText) : List RefSegment :=
  match v with
  | none => []
  | some t =>
    if t.isEmpty then []
    else
      let suffix := if endsWithDotChars t.chars then ct "" else ct "."
      [.plain (CleanText.concat [ct " ", ct prefixTxt h, t, suffix])]

def optPlainClause (v : Option CleanText) : List RefSegment :=
  match v with
  | none => []
  | some t =>
    if t.isEmpty then []
    else
      let suffix := if endsWithDotChars t.chars then ct "" else ct "."
      [.plain (CleanText.concat [ct " ", t, suffix])]

def translatorClause (lang : Option CleanText) (tr : Option CleanText) : List RefSegment :=
  match tr with
  | none => []
  | some t =>
    if t.isEmpty then []
    else
      let lead := match lang with
        | some l =>
          if l.isEmpty then ct " Translated by "
          else CleanText.concat [ct " Translated from the ", l, ct " by "]
        | none => ct " Translated by "
      let suffix := if endsWithDotChars t.chars then ct "" else ct "."
      [.plain (CleanText.concat [lead, t, suffix])]

def publisherClause (pub : Option CleanText) (series : Option CleanText) : List RefSegment :=
  let pubSeg : List RefSegment := optPlainClause pub
  let serSeg : List RefSegment := optPlainClause series
  pubSeg ++ serSeg

def formatDayMonth (d : PartialDate) : Option CleanText :=
  match d.day, d.month with
  | some day, some m =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then none
    else some (CleanText.concat [CleanText.ofNat day, ct " ", mn])
  | none, some m =>
    let mn := PartialDate.monthNameClean m
    if mn.isEmpty then none else some mn
  | _, _ => none

def dateStatusDayMonth : DateStatus → Option CleanText
  | .published d => formatDayMonth d
  | .advanceOnline d => formatDayMonth d
  | _ => none

def bracketTag (tag : Option CleanText) : List RefSegment :=
  match tag with
  | none => []
  | some t => if t.isEmpty then [] else [.plain (CleanText.concat [ct " [", t, ct "]"])]

def parenClause (v : Option CleanText) : List RefSegment :=
  match v with
  | none => []
  | some t => if t.isEmpty then [] else [.plain (CleanText.concat [ct " (", t, ct ")"])]

def translatedTitleSeg (t : Option CleanText) : List RefSegment :=
  bracketTag t

def quotedTitle (t : CleanText) : CleanText :=
  CleanText.concat [ct "'", t, ct "'"]

def serviceAvailableAt (service : Option CleanText) (italicService : Bool)
    (accessed : Option PartialDate) : List RefSegment :=
  match service with
  | none => []
  | some s =>
    if s.isEmpty then []
    else
      let svcSegs : List RefSegment :=
        if italicService then [.plain (ct " Available at: "), .italic s]
        else [.plain (CleanText.append (ct " Available at: ") s)]
      let accSeg : List RefSegment := match accessed with
        | some acc => [.accessed acc]
        | none => []
      svcSegs ++ accSeg

def periodOrEmpty (t : CleanText) : CleanText :=
  if endsWithTerminalPunct t.chars then ct "" else ct "."

def volumeIssueText (vol : Option CleanText) (iss : Option CleanText) : Option CleanText :=
  match vol, iss with
  | some v, some i =>
    if v.isEmpty then
      if i.isEmpty then none else some (CleanText.concat [ct "(", i, ct ")"])
    else if i.isEmpty then some v
    else some (CleanText.concat [v, ct "(", i, ct ")"])
  | some v, none => if v.isEmpty then none else some v
  | none, some i => if i.isEmpty then none else some (CleanText.concat [ct "(", i, ct ")"])
  | none, none => none

def commaParts (parts : List (Option CleanText)) : List CleanText :=
  parts.filterMap fun p =>
    match p with
    | some t => if t.isEmpty then none else some t
    | none => none

def commaTail (parts : List (Option CleanText)) : List RefSegment :=
  let ps := commaParts parts
  if ps.isEmpty then [.plain (ct ".")]
  else [.plain (CleanText.concat [ct ", ", CleanText.intercalate (ct ", ") ps, ct "."])]

def articleHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) (title : CleanText) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  if r.creators.isEmpty then
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr, ct ", "])]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "', "])]

def italicWorkHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) (title : CleanText) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  if r.creators.isEmpty then
    titleSeg ++ [.plain (CleanText.append (ct " ") yr)]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " "])] ++
    titleSeg

def missingDiag (code : String) (msg : String) (id : RecordId) (sev : Severity := .error)
    (hc : isCleanChars code.toList = true := by decide)
    (hm : isCleanChars msg.toList = true := by decide) : Diagnostic :=
  { code := ct code hc, severity := sev, recordId := some id, message := ct msg hm }

end FormatCommon

end CampCite.CTR13
