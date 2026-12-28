import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon

namespace CampCite.APA7

open CampCite.Core
open CampCite.APA7.FormatCommon

namespace FormatMeta

def sameEntity (a b : CleanText) : Bool :=
  !a.isEmpty && !b.isEmpty && foldSortChars a.chars == foldSortChars b.chars

def normalizeHandleAPA (h : CleanText) : CleanText :=
  let t := Title.trimCollapseClean h
  match t.chars with
  | [] => CleanText.empty
  | '@' :: _ => t
  | 'u' :: '/' :: _ | 'U' :: '/' :: _ => t
  | _ => CleanText.append (ct "@") t

def isExecProducerRole : ContributorRole → Bool
  | .custom lbl =>
    let low := foldSortChars lbl.chars
    low == "executive producer".toList || low == "executive_producer".toList ||
    low == "executiveproducer".toList
  | _ => false

def isExecProducer : Contributor → Bool
  | .person p => isExecProducerRole p.role
  | .organisation _ => false

def avPrimaryCreators (r : APARecord) : List Contributor :=
  let cs := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
  if !cs.isEmpty then cs
  else
    let oth := r.otherContributors.filterMap Core.FormatNormalize.normalizeContributor?
    if oth.isEmpty then []
    else
      match r.apaSection with
      | .ch10_12_tv_episode | .ch10_13_podcast_episode =>
        let nonEp := oth.filter (fun c => !isExecProducer c)
        if nonEp.isEmpty then oth else nonEp
      | _ => oth

def dedupeContributors (cs : List Contributor) : List Contributor :=
  let rec go (seen : KeySet ContributorSortKey) : List Contributor → List Contributor
    | [] => []
    | c :: rest =>
      let k := contributorSortKey c
      if seen.contains cmpContributorSortKey k then go seen rest
      else c :: go (seen.insert cmpContributorSortKey k) rest
  go .empty cs

/-- Resolve primary creators & optional lead role suffix across all APA 7th sections. -/
def effectiveCreators (r : APARecord) : List Contributor × Option CleanText :=
  if r.apaSection.isLegal then ([], none)
  else if r.apaSection.isAudiovisual then
    let av := dedupeContributors (avPrimaryCreators r)
    if !av.isEmpty then (av, none)
    else
      match Core.FormatNormalize.optTrimNonBlank r.handle with
      | some h =>
        let hn := normalizeHandleAPA h
        if hn.isEmpty then ([], none)
        else ([.person { surname := hn, initials := CleanText.empty, isMononym := true }], none)
      | none =>
        let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
        if eds.isEmpty then ([], none)
        else (eds, some (if eds.length > 1 then ct " (Eds.)" else ct " (Ed.)"))
  else
    let cs := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
    if !cs.isEmpty then (cs, none)
    else if r.apaSection == .ch10_15_social then
      match Core.FormatNormalize.optTrimNonBlank r.handle with
      | some h =>
        let hn := normalizeHandleAPA h
        if hn.isEmpty then ([], none)
        else ([.person { surname := hn, initials := CleanText.empty, isMononym := true }], none)
      | none => ([], none)
    else
      let eds := r.editors.filterMap Core.FormatNormalize.normalizeContributor?
      let allowEds := r.apaSection != .ch10_3_chapter && r.apaSection != .ch10_5_proceedings
      if allowEds && !eds.isEmpty then
        (eds, some (if eds.length > 1 then ct " (Eds.)" else ct " (Ed.)"))
      else if r.apaSection == .ch10_16_webpage then
        match Core.FormatNormalize.optTrimNonBlank r.publisher with
        | some pub => ([.organisation { name := pub }], none)
        | none => ([], none)
      else ([], none)

def soleOrgAuthor (r : APARecord) : Option Organisation :=
  match (effectiveCreators r).1 with
  | [.organisation o] => some (Core.FormatNormalize.normalizeOrg o)
  | _ => none

/-- APA 7th §9.11 / §9.29 / §9.44: include sub-agency `parentName`, omit publisher if identical to sole org. -/
def publisherSegs (r : APARecord) (pubOpt : Option CleanText) (includeParent : Bool := true) :
    List APASegment :=
  let soleOrg := soleOrgAuthor r
  let soleName := match soleOrg with | some o => o.name | none => CleanText.empty
  let parentOpt : Option CleanText :=
    if !includeParent then none
    else match soleOrg with
      | some o =>
        match o.parentName with
        | some p => if sameEntity o.name p then none else some p
        | none => none
      | none => none
  let cleanPub : Option CleanText :=
    match pubOpt.bind (fun p => Core.FormatNormalize.optTrimNonBlank (some p)) with
    | some p => if sameEntity soleName p then none else some p
    | none => none
  let parts : List CleanText :=
    match parentOpt, cleanPub with
    | some par, some pub =>
      if sameEntity par pub then [par] else [par, pub]
    | some par, none => [par]
    | none, some pub => [pub]
    | none, none => []
  if parts.isEmpty then []
  else [.plain (CleanText.append (ct " ") (appendPeriodSafe (CleanText.intercalate (ct "; ") parts)))]

private def stripOuterBracketsClean (t : CleanText) : CleanText :=
  let t1 := Title.trimCollapseClean t
  let dropL : CleanText := match h : t1.chars with
    | '[' :: rest =>
      ⟨rest, by
        have hc := t1.clean; rw [h] at hc
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc; exact hc.2⟩
    | _ => t1
  let dropR : CleanText := match h : dropL.chars.reverse with
    | ']' :: rest =>
      ⟨rest.reverse, by
        have hc : isCleanChars dropL.chars.reverse = true := by
          simpa [isCleanChars, List.all_reverse] using dropL.clean
        rw [h] at hc
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc
        simpa [isCleanChars, List.all_reverse] using hc.2⟩
    | _ => dropL
  Title.trimCollapseClean dropR

def translatedTitleText (r : APARecord) : CleanText :=
  match r.translatedTitle with
  | some tt =>
    let clean := stripOuterBracketsClean tt
    if clean.isEmpty then CleanText.empty
    else CleanText.concat [ct " [", clean, ct "]"]
  | none => CleanText.empty

def stackedBracketsText (descriptors : List CleanText) (genre : Option CleanText)
    (defaultGenre : Option CleanText := none) : CleanText :=
  let rawList := descriptors ++ (match genre with | some g => [g] | none => [])
  let rec dedup (seen : KeySet (List Char)) : List CleanText → List CleanText
    | [] => []
    | x :: xs =>
      let cleaned := stripOuterBracketsClean x
      if cleaned.isEmpty then dedup seen xs
      else
        let key := foldSortChars cleaned.chars
        if seen.contains cmpCharList key then dedup seen xs
        else capitalizeFirstChar cleaned :: dedup (seen.insert cmpCharList key) xs
  let labels := dedup .empty rawList
  let finalLabels :=
    if !labels.isEmpty then labels
    else match defaultGenre with
      | some d =>
        let cleaned := stripOuterBracketsClean d
        if cleaned.isEmpty then [] else [capitalizeFirstChar cleaned]
      | none => []
  finalLabels.foldr
    (fun lbl acc => CleanText.append (ct " [") (CleanText.append lbl (CleanText.append (ct "]") acc)))
    CleanText.empty

def stripLeadingPrefixes (prefixes : List (List Char)) (t : CleanText)
    (fallbackOriginal : Bool := true) : CleanText :=
  let cs := t.chars
  let low := cs.map Title.asciiToLower
  let trimmed := match prefixes.find? (fun p => listHasPrefix low p) with
    | none => cs.dropWhile (fun c => c == ' ')
    | some p => (cs.drop p.length).dropWhile (fun c => c == ' ')
  match CleanText.ofChars? trimmed with
  | some r => if fallbackOriginal && r.isEmpty then t else r
  | none => t

def formatBookVolume (v : CleanText) : CleanText :=
  let cs := v.chars
  if listHasPrefix cs ['V', 'o', 'l', '.'] || listHasPrefix cs ['V', 'o', 'l', 's', '.'] then v
  else
    let isPlural := cs.contains '–' || cs.contains '-' || cs.contains ',' || cs.contains '&'
    if isPlural then CleanText.append (ct "Vols. ") v
    else CleanText.append (ct "Vol. ") v

def formatVersionAPA (v : CleanText) : CleanText :=
  let cs := v.chars
  let low := foldSortChars cs
  if listHasPrefix low "version".toList then capitalizeFirstChar v
  else
    match h : v.chars with
    | 'v' :: d :: rest =>
      if '0' <= d && d <= '9' then
        let body : CleanText := ⟨d :: rest, by
          have hc := v.clean
          rw [h] at hc
          simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hc ⊢
          exact hc.2⟩
        CleanText.append (ct "Version ") body
      else v
    | 'V' :: d :: _ =>
      if '0' <= d && d <= '9' then CleanText.append (ct "Version ") v
      else v
    | d :: _ =>
      if '0' <= d && d <= '9' then CleanText.append (ct "Version ") v
      else v
    | [] => CleanText.empty

def formatArticleNumber (num : CleanText) : CleanText :=
  if listHasPrefix num.chars "Article ".toList then num
  else CleanText.append (ct "Article ") num

def formatJournalLocator (artNum : Option CleanText) (loc : Option Locator) : Option CleanText :=
  match Core.FormatNormalize.optTrimNonBlank artNum with
  | some anum => some (formatArticleNumber anum)
  | none =>
    match loc with
    | none => none
    | some l =>
      if !l.isValid then none
      else
        match l with
        | .single p => some (CleanText.ofNat p)
        | .numericRange s f =>
          some (CleanText.concat [CleanText.ofNat s, enDashClean, CleanText.ofNat f])
        | .alphaRange s f => some (CleanText.concat [s, enDashClean, f])
        | .articleNumber num => some (formatArticleNumber num)
        | .roman v => some v
        | .list ps => some (CleanText.intercalate (ct ", ") ps)
        | other => some other.renderInRef

def formatBookLocator (loc : Option Locator) : Option CleanText :=
  match loc with
  | none => none
  | some l =>
    if !l.isValid then none
    else some l.renderInText

def volumeIssueSegs (vol iss supp : Option CleanText) : List APASegment :=
  let parenContent : Option CleanText :=
    match iss, supp with
    | some i, some s => some (CleanText.concat [i, ct ", ", s])
    | some i, none => some i
    | none, some s => some s
    | none, none => none
  match vol, parenContent with
  | some v, some p => [.plain (ct ", "), .italic v, .plain (CleanText.concat [ct "(", p, ct ")"])]
  | some v, none => [.plain (ct ", "), .italic v]
  | none, some p => [.plain (CleanText.concat [ct ", (", p, ct ")"])]
  | none, none => []

def journalSourceBlock (r : APARecord) : List APASegment :=
  let journalSeg : List APASegment :=
    match r.containerTitle with
    | some c =>
      let jTxt := renderContainerTitle r.containerPreserveCase c
      if jTxt.isEmpty then [] else [.italic jTxt]
    | none => []
  let volIss := volumeIssueSegs r.volume r.issue r.supplement
  let pagesSeg : List APASegment :=
    match formatJournalLocator r.articleNumber r.locator with
    | some pg => [.plain (CleanText.append (ct ", ") pg)]
    | none => []
  let core := journalSeg ++ volIss ++ pagesSeg
  if core.isEmpty then []
  else appendTerminalPeriodSegs core

def bookChapterSourceBlock (r : APARecord) : List APASegment :=
  let bookTitle : CleanText := match r.containerTitle with
    | some c => renderContainerSentence r.containerPreserveCase c
    | none => CleanText.empty
  let edNames := r.editors.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  let edStr := joinNaturalNamesAPA edNames
  let edLbl := if edNames.length == 1 then ct "Ed." else ct "Eds."
  if bookTitle.isEmpty && edStr.isEmpty then []
  else
    let edSegs : List APASegment :=
      if edStr.isEmpty then []
      else if bookTitle.isEmpty then [.plain (CleanText.concat [edStr, ct " (", edLbl, ct ")"])]
      else [.plain (CleanText.concat [edStr, ct " (", edLbl, ct "), "])]
    let titleSegs : List APASegment :=
      if bookTitle.isEmpty then []
      else match r.volumeTitle with
        | some vt =>
          let vtTxt := renderTextSentence r.volumeTitlePreserveCase vt
          let volSeg := match r.volume with
            | some v => CleanText.concat [formatBookVolume v, ct ". ", vtTxt]
            | none => vtTxt
          let sep := match bookTitle.chars.getLast? with
            | some ':' | some '?' | some '!' => ct " "
            | _ => ct ": "
          [.italic (CleanText.concat [bookTitle, sep, volSeg])]
        | none => [.italic bookTitle]
    let volPart := if r.volumeTitle.isSome then none else r.volume.map formatBookVolume
    let artPart := r.articleNumber.map formatArticleNumber
    let pagePart := formatBookLocator r.locator
    let idParts := [r.edition, volPart, artPart, pagePart].filterMap id
    let parenSeg : List APASegment :=
      if idParts.isEmpty then []
      else [.plain (CleanText.concat [ct " (", CleanText.intercalate (ct ", ") idParts, ct ")"])]
    appendTerminalPeriodSegs ([.plain (ct "In ")] ++ edSegs ++ titleSegs ++ parenSeg)

def formatAuthorDateHead (r : APARecord) (suffix : Option Char)
    (titleSegs : List APASegment) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.formatRefDate r.apaSection r.date suffix, ct ")."]
  let (cs, explicitRole) := effectiveCreators r
  let names := cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty)
  let base := joinRefAuthorsAPA names
  let authors :=
    if base.isEmpty then CleanText.empty
    else match explicitRole with
      | some roleSuf => CleanText.append base roleSuf
      | none => match leadRoleSuffixAPA cs with
        | some roleSuf => CleanText.append base roleSuf
        | none => base
  if authors.isEmpty then
    if titleSegs.isEmpty then [.plain dateParen]
    else titleSegs ++ [.plain (CleanText.append (ct " ") dateParen)]
  else
    let authTerm := appendPeriodSafe authors
    if titleSegs.isEmpty then
      [.plain (CleanText.concat [authTerm, ct " ", dateParen])]
    else
      [.plain (CleanText.concat [authTerm, ct " ", dateParen, ct " "])] ++ titleSegs

def isStandaloneWorkRecord (r : APARecord) : Bool :=
  match r.apaSection with
  | .ch10_2_reference_work | .ch09_other => r.containerTitle.isNone
  | sec => sec.isStandaloneWork

/-- APA 7th §8.14: shorten no-author title by splitting before `:` and taking first 4 words if > 5 words. -/
def shortenNoAuthorTitle (wt : WorkTitle) : WorkTitle :=
  let beforeColon := wt.tokens.takeWhile fun tok =>
    match tok with
    | .punct p => p.chars != [':']
    | _ => true
  let base := if Title.hasSubstantiveToken beforeColon then beforeColon else wt.tokens
  let wordCount := base.foldl (fun acc tok => match tok with | .punct _ => acc | _ => acc + 1) 0
  if wordCount <= 5 then { tokens := base }
  else
    let rec takeWords (rem : Nat) : List TitleToken → List TitleToken
      | [] => []
      | tok :: rest =>
        match tok with
        | .punct p =>
          if rem == 0 then []
          else .punct p :: takeWords rem rest
        | wordTok =>
          if rem == 0 then []
          else wordTok :: takeWords (rem - 1) rest
    { tokens := takeWords 4 base }

def translatorsParenSeg (r : APARecord) : List APASegment :=
  let names := r.translators.map contributorNaturalNameAPA |>.filter (fun n => !n.isEmpty)
  if names.isEmpty then []
  else [.plain (CleanText.concat [ct " (", joinNaturalNamesAPA names, ct ", Trans.)"])]

end FormatMeta

end CampCite.APA7
