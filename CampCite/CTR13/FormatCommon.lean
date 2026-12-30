import CampCite.Core
import CampCite.CTR13.Section
import CampCite.CTR13.FormatNormalize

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
  | [a, b] => CleanText.append a (CleanText.append (ct " and ") b)
  | a :: rest =>
    let rec go : List CleanText → CleanText
      | [] => CleanText.empty
      | [last] => CleanText.append (ct " and ") last
      | mid :: more => CleanText.append (ct ", ") (CleanText.append mid (go more))
    CleanText.append a (go rest)

def endsWithTerminalPunct (cs : List Char) : Bool :=
  match cs.reverse.dropWhile (fun c => c == '"' || c == '”') with
  | '.' :: _ | '?' :: _ | '!' :: _ => true
  | _ => false

def needsPerPersonRoles : List Contributor → Bool
  | [] | [_] => false
  | .person p :: rest =>
    rest.any fun c => match c with
      | .person q => q.role != p.role
      | .organisation _ => p.role != .author
  | .organisation _ :: rest =>
    rest.any fun c => match c with
      | .person q => q.role != .author
      | .organisation _ => false

def personRefNameWithOwnRole (p : Person) : CleanText :=
  let base := personRefName p
  match roleSuffix p.role false with
  | none => base
  | some suf => CleanText.append base suf

def formatRefCreators (listAll : Bool) (cs : List Contributor) : List RefSegment :=
  if needsPerPersonRoles cs && (listAll || cs.length < 4) then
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

def editedByClause (es : List Contributor) : List RefSegment :=
  match es with
  | [] => []
  | _ =>
    let names := es.map fun c => match c with
      | .person p => personInitialsFirst p
      | .organisation o => o.name
    let joined := joinNamesAnd names
    if joined.isEmpty then []
    else [.plain (CleanText.concat [ct " Edited by ", joined,
      if endsWithTerminalPunct joined.chars then ct "" else ct "."])]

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
  let norm := cs.map FormatNormalize.normalizeContributor
  match norm with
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

abbrev isMissingText (v : Option CleanText) : Bool :=
  FormatNormalize.isMissingText v

abbrev isMissingContainer (c : Option ContainerTitle) : Bool :=
  FormatNormalize.isMissingContainer c

def nonEmpty (v : Option CleanText) : Option CleanText :=
  FormatNormalize.optTrimNonBlank v

def nonEmptyContainer (c : Option ContainerTitle) : Option ContainerTitle :=
  FormatNormalize.optTrimContainer c

def firstNonEmptyOpt (a b : Option CleanText) : Option CleanText :=
  match nonEmpty a with
  | some t => some t
  | none => nonEmpty b

def periodOrEmpty (t : CleanText) : CleanText :=
  if endsWithTerminalPunct t.chars then ct "" else ct "."

def optSentence (prefixTxt : String) (h : isCleanChars prefixTxt.toList = true := by decide)
    (v : Option CleanText) : List RefSegment :=
  match nonEmpty v with
  | none => []
  | some t =>
    [.plain (CleanText.concat [ct " ", ct prefixTxt h, t, periodOrEmpty t])]

def optPlainClause (v : Option CleanText) : List RefSegment :=
  match nonEmpty v with
  | none => []
  | some t =>
    [.plain (CleanText.concat [ct " ", t, periodOrEmpty t])]

def translatorClause (lang : Option CleanText) (tr : Option CleanText) : List RefSegment :=
  match nonEmpty tr with
  | none => []
  | some t =>
    let lead := match nonEmpty lang with
      | some l => CleanText.concat [ct " Translated from the ", l, ct " by "]
      | none => ct " Translated by "
    [.plain (CleanText.concat [lead, t, periodOrEmpty t])]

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

def volumeIssueText (vol : Option CleanText) (iss : Option CleanText) : Option CleanText :=
  match nonEmpty vol, nonEmpty iss with
  | some v, some i => some (CleanText.concat [v, ct "(", i, ct ")"])
  | some v, none => some v
  | none, some i => some (CleanText.concat [ct "(", i, ct ")"])
  | none, none => none

def commaParts (parts : List (Option CleanText)) : List CleanText :=
  parts.filterMap nonEmpty

def commaTail (parts : List (Option CleanText)) : List RefSegment :=
  let ps := commaParts parts
  if ps.isEmpty then [.plain (ct ".")]
  else
    let body := CleanText.intercalate (ct ", ") ps
    [.plain (CleanText.concat [ct ", ", body, periodOrEmpty body])]

def articleHeadTerm (listAll : Bool) (r : CTRRecord) (suffix : Option Char)
    (title : CleanText) (hasFollowing : Bool) : List RefSegment :=
  let yr := yearParen r.date suffix
  let sep := if hasFollowing then ct ", " else ct "."
  if r.creators.isEmpty then
    [.plain (CleanText.concat [ct "'", title, ct "' ", yr, sep])]
  else
    formatRefCreators listAll r.creators ++
    [.plain (CleanText.concat [ct " ", yr, ct " '", title, ct "'", sep])]

def articleHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) (title : CleanText) :
    List RefSegment :=
  articleHeadTerm listAll r suffix title true

private def startsWithSingleDot : List Char → Bool
  | '.' :: '.' :: _ => false
  | '.' :: _ => true
  | _ => false

private def segEndsWithTermPunct : Option RefSegment → Bool
  | none => false
  | some (.plain t) => endsWithTerminalPunct t.chars
  | some (.italic t) => endsWithTerminalPunct t.chars
  | some (.doi u) => endsWithTerminalPunct u.raw.chars
  | some (.url u) => endsWithTerminalPunct u.raw.chars
  | some (.accessed _) => true

private def dedupBoundaryDotsAux (prev : Option RefSegment) : List RefSegment → List RefSegment
  | [] => []
  | seg :: rest =>
    match seg with
    | .plain t =>
      if t.isEmpty then dedupBoundaryDotsAux prev rest
      else if startsWithSingleDot t.chars && segEndsWithTermPunct prev then
        let t' := FormatNormalize.stripLeadingSingleDotClean t
        if t'.isEmpty then dedupBoundaryDotsAux prev rest
        else .plain t' :: dedupBoundaryDotsAux (some (.plain t')) rest
      else
        .plain t :: dedupBoundaryDotsAux (some (.plain t)) rest
    | .italic t =>
      let nextPrev := if t.isEmpty then prev else some (.italic t)
      .italic t :: dedupBoundaryDotsAux nextPrev rest
    | .doi u => .doi u :: dedupBoundaryDotsAux (some (.doi u)) rest
    | .url u => .url u :: dedupBoundaryDotsAux (some (.url u)) rest
    | .accessed d => .accessed d :: dedupBoundaryDotsAux (some (.accessed d)) rest

def dedupBoundaryDots (segs : List RefSegment) : List RefSegment :=
  dedupBoundaryDotsAux none segs

def italicWorkHead (listAll : Bool) (r : CTRRecord) (suffix : Option Char) (title : CleanText) :
    List RefSegment :=
  let yr := yearParen r.date suffix
  let titleSeg : List RefSegment := if title.isEmpty then [] else [.italic title]
  if r.creators.isEmpty then
    if titleSeg.isEmpty then [.plain yr]
    else titleSeg ++ [.plain (CleanText.append (ct " ") yr)]
  else if titleSeg.isEmpty then
    formatRefCreators listAll r.creators ++ [.plain (CleanText.append (ct " ") yr)]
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
