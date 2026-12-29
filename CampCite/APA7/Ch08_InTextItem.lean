import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch11_Legal
import CampCite.APA7.Ch09_Sort
import CampCite.APA7.Ch08_Disambiguate

namespace CampCite.APA7

open CampCite.Core
open CampCite.APA7.FormatCommon

namespace InText

abbrev OrgSet := KeySet (List Char)

private def isAttachingPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ';' || c == '.' || c == ':'

private def formatPrefix (pOpt : Option CleanText) : List APASegment :=
  match pOpt with
  | none => []
  | some p =>
    if CleanText.isBlank p then []
    else if p.chars.getLast?.map isUnicodeWhitespace == some true then [.plain p]
    else [.plain (CleanText.append p (ct " "))]

private def formatSuffix (sOpt : Option CleanText) : List APASegment :=
  match sOpt with
  | none => []
  | some s =>
    if CleanText.isBlank s then []
    else
      match s.chars.head? with
      | some c =>
        if isAttachingPunct c then [.plain s]
        else [.plain (CleanText.append (ct " ") s)]
      | none => []

private def joinNamesInText (useAmp : Bool) (names : List CleanText) : CleanText :=
  let conj := if useAmp then ct " & " else ct " and "
  let oxford := if useAmp then ct ", & " else ct ", and "
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, conj, b]
  | a :: rest =>
    let rec go : List CleanText → CleanText
      | [] => CleanText.empty
      | [last] => CleanText.append oxford last
      | mid :: more => CleanText.concat [ct ", ", mid, go more]
    CleanText.append a (go rest)

/-- APA 7th §8.21: parenthetical `(Org [ABBR], 2020)` vs narrative `Org (ABBR, 2020)` or `Org (ABBR)`, then `ABBR`. -/
private def orgInTextDisplay (idx : APADocIndex) (seenOrgs : OrgSet) (isNarrative isSingle : Bool)
    (o : Organisation) : CleanText × Option CleanText × OrgSet :=
  let o' := Core.FormatNormalize.normalizeOrg o
  if o'.name.isEmpty then (CleanText.empty, none, seenOrgs)
  else
    match o'.shortName with
    | some sn =>
      let nameKey := normalizeOrgKey o'.name
      let snKey := normalizeOrgKey sn
      if snKey.isEmpty || snKey == nameKey || idx.isCollidingOrgShortName sn then
        (o'.name, none, seenOrgs)
      else if seenOrgs.contains cmpCharList nameKey then
        (sn, none, seenOrgs)
      else
        let seen' := seenOrgs.insert cmpCharList nameKey
        if isNarrative && isSingle then (o'.name, some sn, seen')
        else if isNarrative then (CleanText.concat [o'.name, ct " (", sn, ct ")"], none, seen')
        else (CleanText.concat [o'.name, ct " [", sn, ct "]"], none, seen')
    | none => (o'.name, none, seenOrgs)

private def contributorTracked (idx : APADocIndex) (seenOrgs : OrgSet)
    (isNarrative isSingle withInit : Bool) : Contributor → CleanText × Option CleanText × OrgSet
  | .person p => (personInTextNameAPA withInit p, none, seenOrgs)
  | .organisation o => orgInTextDisplay idx seenOrgs isNarrative isSingle o

private def mapContributorsTracked (idx : APADocIndex) (seenOrgs : OrgSet)
    (isNarrative withLeadInit : Bool) (cs : List Contributor) : List CleanText × OrgSet :=
  let rec go (isFirst : Bool) (seen : OrgSet) : List Contributor → List CleanText × OrgSet
    | [] => ([], seen)
    | c :: rest =>
      let (nm, _, s1) := contributorTracked idx seen isNarrative false (isFirst && withLeadInit) c
      let (more, s2) := go false s1 rest
      (nm :: more, s2)
  go true seenOrgs cs

structure CreatorRender where
  segs : List APASegment
  isQuotedTitle : Bool := false
  narrativeAbbrev : Option CleanText := none

private def renderNoAuthorHeading (r : APARecord) : CreatorRender :=
  let txt := renderNoAuthorTitleText r
  if !txt.isEmpty then
    if FormatMeta.isStandaloneWorkRecord r then
      { segs := [.italic txt] }
    else
      { segs := [.plain (CleanText.concat [ct "\"", txt, ct "\""])], isQuotedTitle := true }
  else match reviewGenreBracket? r with
    | some g => { segs := [.plain g] }
    | none => match r.url with
      | some u => { segs := [.plain u.raw] }
      | none => match r.doi with
        | some d => { segs := [.plain d.raw] }
        | none => { segs := [] }

private def renderPersonalCommCreators (useAmp hasEtAl : Bool) (cs : List Contributor) :
    List APASegment :=
  let names := cs.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  match names with
  | [] => []
  | [n] => if hasEtAl then [.plain (CleanText.append n (ct " et al."))] else [.plain n]
  | n :: _ =>
    if hasEtAl || names.length >= 3 then [.plain (CleanText.append n (ct " et al."))]
    else [.plain (joinNamesInText useAmp names)]

def renderCreatorsTracked (idx : APADocIndex) (seenOrgs : OrgSet)
    (useAmp : Bool) (isNarrative : Bool) (r : APARecord) : CreatorRender × OrgSet :=
  if r.apaSection.isLegal then
    let lbl := Ch11_Legal.legalInTextLabel r
    let isItalic := r.apaSection == .ch11_4_case || Ch11_Legal.isHearingRecord r
    let seg := if isItalic then APASegment.italic lbl else APASegment.plain lbl
    ({ segs := [seg] }, seenOrgs)
  else
    let cs := normalizedCreators r
    if cs.isEmpty then (renderNoAuthorHeading r, seenOrgs)
    else if isPersonalComm r then ({ segs := renderPersonalCommCreators useAmp r.hasEtAl cs }, seenOrgs)
    else
      let withInit := idx.needsLeadInitial r
      if !r.hasEtAl && cs.length == 1 then
        let c := cs.head?.getD (.organisation { name := CleanText.empty })
        let (nm, abbr, seen') := contributorTracked idx seenOrgs isNarrative true withInit c
        if nm.isEmpty then ({ segs := [] }, seen')
        else ({ segs := [.plain nm], narrativeAbbrev := abbr }, seen')
      else if !r.hasEtAl && cs.length == 2 then
        let (names, seen') := mapContributorsTracked idx seenOrgs isNarrative withInit cs
        ({ segs := [.plain (joinNamesInText useAmp names)] }, seen')
      else
        let k := idx.etAlDisplayCount r
        if k >= cs.length then
          let (names, seen') := mapContributorsTracked idx seenOrgs isNarrative withInit cs
          if r.hasEtAl then
            let suf := if names.length <= 1 then ct " et al." else ct ", et al."
            ({ segs := [.plain (CleanText.append (CleanText.intercalate (ct ", ") names) suf)] }, seen')
          else ({ segs := [.plain (joinNamesInText useAmp names)] }, seen')
        else if k <= 1 then
          let lead := cs.head?.getD (.organisation { name := CleanText.empty })
          let (nm, _, seen') := contributorTracked idx seenOrgs isNarrative false withInit lead
          ({ segs := [.plain (CleanText.append nm (ct " et al."))] }, seen')
        else
          let (names, seen') := mapContributorsTracked idx seenOrgs isNarrative withInit (cs.take k)
          let joined := CleanText.intercalate (ct ", ") names
          ({ segs := [.plain (CleanText.append joined (ct ", et al."))] }, seen')

def recordDateTextOpt (idx : APADocIndex) (r : APARecord) : Option CleanText :=
  if isPersonalComm r then some (FormatDates.personalCommDateText r.genre r.date)
  else if r.apaSection.isLegal then Ch11_Legal.legalInTextDate r (idx.suffixFor r.id)
  else some (FormatDates.inTextDate r.date r.originalDate (idx.suffixFor r.id) r.isOngoing)

private def itemDateOpt (idx : APADocIndex) (item : CitationItem) (r : APARecord)
    (isSecondary : Bool) : Option CleanText :=
  if item.suppressDate then none
  else if isSecondary && r.date == .noDate && !r.apaSection.isLegal then none
  else recordDateTextOpt idx r

def dateWithLocatorOpt (dateOpt : Option CleanText) (loc : Option Locator) : Option CleanText :=
  let locTxt : Option CleanText := match loc with
    | none => none
    | some l => if l.isValid then some l.renderInText else none
  match dateOpt, locTxt with
  | some d, some l => some (CleanText.concat [d, ct ", ", l])
  | some d, none => some d
  | none, some l => some l
  | none, none => none

private def combineCreatorAndTailOpt (cr : CreatorRender) (tailOpt : Option CleanText) :
    List APASegment :=
  match tailOpt with
  | none => cr.segs
  | some tail =>
    if cr.segs.isEmpty then [.plain tail]
    else if cr.isQuotedTitle then
      match cr.segs with
      | [.plain t] => [.plain (CleanText.concat [appendCommaInsideQuote t, ct " ", tail])]
      | segs => segs ++ [.plain (CleanText.append (ct ", ") tail)]
    else
      cr.segs ++ [.plain (CleanText.append (ct ", ") tail)]

/-- APA 7th §8.6: secondary citations use `as cited in`. -/
private def asCitedInTail (idx : APADocIndex) (seenOrgs : OrgSet)
    (secId : RecordId) (loc : Option Locator) (withComma : Bool := true) : List APASegment × OrgSet :=
  let pfx := if withComma then ct ", as cited in " else ct "as cited in "
  match idx.lookupRecord secId with
  | none => ([.plain (CleanText.append pfx secId)], seenOrgs)
  | some secRec =>
    if secRec.apaSection.isUnsupported then ([], seenOrgs)
    else
      let (cr, seen') := renderCreatorsTracked idx seenOrgs true false secRec
      let yrLoc := dateWithLocatorOpt (recordDateTextOpt idx secRec) loc
      ([.plain pfx] ++ combineCreatorAndTailOpt cr yrLoc, seen')

def renderParentheticalItem (idx : APADocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List APASegment × OrgSet :=
  let pre := formatPrefix item.prefixText
  let suf := formatSuffix item.suffixText
  let (core, seen') : List APASegment × OrgSet :=
    match idx.lookupRecord item.recordId with
    | none => ([.plain item.recordId], seenOrgs)
    | some rec =>
      if rec.apaSection.isUnsupported then ([], seenOrgs)
      else
        let (cr, s1) :=
          if item.suppressAuthor then ({ segs := [] }, seenOrgs)
          else renderCreatorsTracked idx seenOrgs true false rec
        match item.secondaryOf with
        | some secId =>
          let lead := combineCreatorAndTailOpt cr (itemDateOpt idx item rec true)
          let (tail, s2) := asCitedInTail idx s1 secId item.locator (!lead.isEmpty)
          (lead ++ tail, s2)
        | none =>
          (combineCreatorAndTailOpt cr (dateWithLocatorOpt (itemDateOpt idx item rec false) item.locator), s1)
  if core.isEmpty then ([], seen')
  else (pre ++ core ++ suf, seen')

def renderNarrativeItem (idx : APADocIndex) (seenOrgs : OrgSet)
    (item : CitationItem) : List APASegment × OrgSet :=
  match idx.lookupRecord item.recordId with
  | none => ([.plain item.recordId], seenOrgs)
  | some rec =>
    if rec.apaSection.isUnsupported then ([], seenOrgs)
    else
      let pre := formatPrefix item.prefixText
      let suf := formatSuffix item.suffixText
      let (cr, s1) :=
        if item.suppressAuthor then ({ segs := [] }, seenOrgs)
        else renderCreatorsTracked idx seenOrgs false true rec
      let abbrPre : List APASegment := match cr.narrativeAbbrev with
        | some sn => [.plain (CleanText.append sn (ct ", "))]
        | none => []
      let (inner, s2) : List APASegment × OrgSet :=
        match item.secondaryOf with
        | some secId =>
          let pDate := itemDateOpt idx item rec true
          let (tail, s') := asCitedInTail idx s1 secId item.locator pDate.isSome
          let lead := match pDate with | some d => [.plain d] | none => []
          (lead ++ tail, s')
        | none =>
          match dateWithLocatorOpt (itemDateOpt idx item rec false) item.locator with
          | some t => ([.plain t], s1)
          | none => ([], s1)
      let parenBody := abbrPre ++ pre ++ inner ++ suf
      if parenBody.isEmpty then (cr.segs, s2)
      else
        let parenPart : List APASegment := [.plain (ct "(")] ++ parenBody ++ [.plain (ct ")")]
        if cr.segs.isEmpty then (parenPart, s2)
        else (cr.segs ++ [.plain (ct " ")] ++ parenPart, s2)

end InText

end CampCite.APA7
