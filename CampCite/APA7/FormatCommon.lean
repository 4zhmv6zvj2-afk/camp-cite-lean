import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatText

namespace CampCite.APA7

open CampCite.Core

inductive APASegment where
  | plain (text : CleanText)
  | italic (text : CleanText)
  | doi (u : NormalizedUrl)
  | url (u : NormalizedUrl)
  | retrieved (d : PartialDate) (u : NormalizedUrl)
  deriving DecidableEq, Repr

namespace FormatCommon

private theorem isCleanChars_drop (n : Nat) (cs : List Char)
    (h : isCleanChars cs = true) : isCleanChars (cs.drop n) = true := by
  induction n generalizing cs with
  | zero => exact h
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
      exact ih rest h.2

private def insertBeforeLastClean (ins : Char) (hIns : isForbiddenControl ins = false)
    (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | [] => t
  | last :: initRev =>
    ⟨(last :: ins :: initRev).reverse, by
      have hClean : isCleanChars (last :: initRev) = true := by
        have h1 : isCleanChars t.chars.reverse = true := by
          rw [isCleanChars_reverse_eq]; exact t.clean
        rw [hRev] at h1
        exact h1
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hClean
      have hInsClean : (!isForbiddenControl ins) = true := by rw [hIns]; rfl
      rw [isCleanChars_reverse_eq]
      simp only [isCleanChars, List.all_cons, hClean.1, hInsClean, hClean.2, Bool.and_self]⟩

private def replaceBeforeLastClean (ins : Char) (hIns : isForbiddenControl ins = false)
    (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | last :: prev :: rest =>
    ⟨(last :: ins :: rest).reverse, by
      have hClean : isCleanChars (last :: prev :: rest) = true := by
        have h1 : isCleanChars t.chars.reverse = true := by
          rw [isCleanChars_reverse_eq]; exact t.clean
        rw [hRev] at h1
        exact h1
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hClean
      have hInsClean : (!isForbiddenControl ins) = true := by rw [hIns]; rfl
      rw [isCleanChars_reverse_eq]
      simp only [isCleanChars, List.all_cons, hClean.1, hInsClean, hClean.2.2, Bool.and_self]⟩
  | _ => t

/-- APA 7th §6.7: place terminal period inside closing double quote; collapse invalid endings and `,"`→`."`. -/
def appendPeriodSafe (t : CleanText) : CleanText :=
  let tc := collapseTerminalPunctClean t
  match tc.chars.reverse with
  | [] => ct "."
  | '.' :: _ | '?' :: _ | '!' :: _ => tc
  | q :: prev :: _ =>
    if isClosingDoubleQuote q then
      if prev == '.' || prev == '?' || prev == '!' then tc
      else if prev == ',' then replaceBeforeLastClean '.' rfl tc
      else insertBeforeLastClean '.' rfl tc
    else CleanText.append tc (ct ".")
  | q :: [] =>
    if isClosingDoubleQuote q then insertBeforeLastClean '.' rfl tc
    else CleanText.append tc (ct ".")

/-- APA 7th §6.7 / §8.14: place in-text comma inside closing double quote (`"Study," 2020`). -/
def appendCommaInsideQuote (t : CleanText) : CleanText :=
  match t.chars.reverse with
  | q :: prev :: _ =>
    if isClosingDoubleQuote q then
      if prev == ',' || prev == '?' || prev == '!' then t
      else insertBeforeLastClean ',' rfl t
    else CleanText.append t (ct ",")
  | _ => CleanText.append t (ct ",")

/-- APA 7th §9.35: canonicalize DOI prefix to `https://doi.org/`. -/
def normalizeDoiClean (raw : CleanText) : CleanText :=
  let low := raw.chars.map Title.asciiToLower
  let dropN :=
    if listHasPrefix low "https://doi.org/".toList then some 16
    else if listHasPrefix low "https://dx.doi.org/".toList then some 19
    else if listHasPrefix low "http://dx.doi.org/".toList then some 18
    else if listHasPrefix low "http://doi.org/".toList then some 15
    else none
  match dropN with
  | some n =>
    let suf : CleanText := ⟨raw.chars.drop n, isCleanChars_drop n raw.chars raw.clean⟩
    CleanText.append (ct "https://doi.org/") suf
  | none => raw

private def hyphenToEnDash (c : Char) : Char :=
  if c == '-' then '–' else c

private theorem hyphenToEnDash_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (cs.map hyphenToEnDash) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    constructor
    case left =>
      unfold hyphenToEnDash
      split <;> first | rfl | exact h.1
    case right =>
      exact ih h.2

def normalizeHyphensClean (t : CleanText) : CleanText :=
  ⟨t.chars.map hyphenToEnDash, hyphenToEnDash_clean t.chars t.clean⟩

def isPunctOnlyClean (t : CleanText) : Bool :=
  !t.chars.any fun c =>
    !Title.isPunctOnlyChar c && c != '“' && c != '”' && c != '‘' && c != '’'

def substantiveText? (t : CleanText) : Option CleanText :=
  let t1 := Title.trimCollapseClean t
  if t1.isEmpty || isPunctOnlyClean t1 then none else some t1

def segmentToRuns : APASegment → List TextRun
  | .plain t => [StyledText.plainRun t]
  | .italic t => [StyledText.italicRun t]
  | .doi u => [StyledText.plainRun (CleanText.append (ct " ") (normalizeDoiClean u.raw))]
  | .url u => [StyledText.plainRun (CleanText.append (ct " ") u.raw)]
  | .retrieved d u =>
    [StyledText.plainRun
      (CleanText.concat [ct " Retrieved ", FormatDates.formatMonthDayYear d, ct ", from ", u.raw])]

def renderSegments (segs : List APASegment) : StyledText :=
  StyledText.normalize (segs.flatMap segmentToRuns)

def segEndsWithTermPunct : APASegment → Bool
  | .plain t | .italic t =>
    match t.chars.reverse with
    | '.' :: _ | '?' :: _ | '!' :: _ => true
    | q :: prev :: _ => isClosingDoubleQuote q && (prev == '.' || prev == '?' || prev == '!')
    | _ => false
  | .doi _ | .url _ | .retrieved _ _ => false

def appendTerminalPeriodSegs : List APASegment → List APASegment
  | [] => [.plain (ct ".")]
  | [seg] =>
    match seg with
    | .plain t =>
      if t.isEmpty then [.plain (ct ".")]
      else [.plain (appendPeriodSafe t)]
    | .italic t =>
      if t.isEmpty then [.plain (ct ".")]
      else
        let tc := collapseTerminalPunctClean t
        if segEndsWithTermPunct (.italic tc) then [.italic tc]
        else if endsWithClosingDoubleQuote tc then [.italic (appendPeriodSafe tc)]
        else [.italic tc, .plain (ct ".")]
    | other => [other]
  | seg :: rest => seg :: appendTerminalPeriodSegs rest

private def stripTitleDotBeforeSuffixSegs : List APASegment → List APASegment
  | [] => []
  | [seg] =>
    match seg with
    | .plain t => [.plain (stripTrailingDotClean (collapseTerminalPunctClean t))]
    | .italic t => [.italic (stripTrailingDotClean (collapseTerminalPunctClean t))]
    | other => [other]
  | seg :: rest => seg :: stripTitleDotBeforeSuffixSegs rest

/-- APA 7th §9.19: strip trailing period (not `?`/`!`) from title before parenthetical or bracket suffix. -/
def titleWithSuffixSegs (titleSegs suffixSegs : List APASegment) : List APASegment :=
  let cleanTitle :=
    if suffixSegs.isEmpty then titleSegs
    else stripTitleDotBeforeSuffixSegs titleSegs
  appendTerminalPeriodSegs (cleanTitle ++ suffixSegs)

def normalizePersonAPA (p : Person) : Person :=
  let p' := Core.FormatNormalize.normalizePerson p
  { p' with
    surname := stripTrailingCommasAndCollapseDots p'.surname
    initials := stripTrailingCommasAndCollapseDots p'.initials }

def normalizeOrgAPA (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripTrailingCommasAndCollapseDots o'.name
    parentName := o'.parentName.map stripTrailingCommasAndCollapseDots }

def personRefNameAPA (p : Person) : CleanText :=
  let p' := normalizePersonAPA p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let base :=
      if p'.initials.isEmpty then p'.surname
      else if p'.surname.isEmpty then p'.initials
      else CleanText.concat [p'.surname, ct " ", p'.initials]
    match p'.suffix with
    | none => base
    | some suf => CleanText.concat [base, ct ", ", suf]
  else
    personRefName p'

def personNaturalNameAPA (p : Person) : CleanText :=
  let p' := normalizePersonAPA p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let base :=
      if p'.initials.isEmpty then p'.surname
      else if p'.surname.isEmpty then p'.initials
      else CleanText.concat [p'.surname, ct " ", p'.initials]
    match p'.suffix with
    | none => base
    | some suf => CleanText.concat [base, ct ", ", suf]
  else
    personInitialsFirst p'

def contributorRefNameAPA : Contributor → CleanText
  | .person p => personRefNameAPA p
  | .organisation o => (normalizeOrgAPA o).name

def contributorNaturalNameAPA : Contributor → CleanText
  | .person p => personNaturalNameAPA p
  | .organisation o => (normalizeOrgAPA o).name

/-- APA 7th §9.8: `, & ` before final author up to 20; first 19 + `, ... ` + last (no `&`) for 21+. -/
def joinRefAuthorsAPA (names : List CleanText) : CleanText :=
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, ct ", & ", b]
  | _ =>
    if names.length >= 21 then
      let first19 := CleanText.intercalate (ct ", ") (names.take 19)
      let last := names.getLast?.getD CleanText.empty
      CleanText.concat [first19, ct ", ... ", last]
    else
      let rec go : List CleanText → CleanText
        | [] => CleanText.empty
        | [last] => CleanText.append (ct ", & ") last
        | mid :: more => CleanText.concat [ct ", ", mid, go more]
      match names with
      | a :: rest => CleanText.append a (go rest)
      | [] => CleanText.empty

def joinRefAuthorsWithEtAl (hasEtAl : Bool) (names : List CleanText) : CleanText :=
  if hasEtAl then
    match names with
    | [] => CleanText.empty
    | _ => CleanText.append (CleanText.intercalate (ct ", ") names) (ct ", et al.")
  else
    joinRefAuthorsAPA names

/-- APA 7th §9.8 / §9.10: natural-order editors/translators; cap at 19 + `, ... ` + last for 21+. -/
def joinNaturalNamesAPA (names : List CleanText) : CleanText :=
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, ct " & ", b]
  | a :: rest =>
    if names.length >= 21 then
      let first19 := CleanText.intercalate (ct ", ") (names.take 19)
      let last := names.getLast?.getD CleanText.empty
      CleanText.concat [first19, ct ", ... ", last]
    else
      let rec go : List CleanText → CleanText
        | [] => CleanText.empty
        | [last] => CleanText.append (ct ", & ") last
        | mid :: more => CleanText.concat [ct ", ", mid, go more]
      CleanText.append a (go rest)

def leadRoleSuffixAPA (cs : List Contributor) : Option CleanText :=
  match cs with
  | [] => none
  | .person p :: rest =>
    let plural := !rest.isEmpty
    match p.role with
    | .author => none
    | .editor => some (if plural then ct " (Eds.)" else ct " (Ed.)")
    | .translator => some (ct " (Trans.)")
    | .compiler => some (if plural then ct " (Comps.)" else ct " (Comp.)")
    | .illustrator => some (ct " (Illus.)")
    | .narrator => some (if plural then ct " (Narrs.)" else ct " (Narr.)")
    | .custom lbl =>
      let lbl' := Title.trimCollapseClean lbl
      if lbl'.isEmpty then none else some (CleanText.concat [ct " (", lbl', ct ")"])
  | .organisation _ :: _ => none

def formatRefAuthors (cs : List Contributor) (hasEtAl : Bool := false) : CleanText :=
  let names := cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty)
  let base := joinRefAuthorsWithEtAl hasEtAl names
  if base.isEmpty then CleanText.empty
  else
    match leadRoleSuffixAPA cs with
    | none => base
    | some suf => CleanText.append base suf

/-- APA 7th §9.16 / §9.34: bare DOI/URL with no trailing period; `Retrieved` only when `isDynamicWeb = true`. -/
def availabilitySegments (doi : Option NormalizedUrl) (url : Option NormalizedUrl)
    (accessed : Option PartialDate) (isDynamicWeb : Bool) : List APASegment :=
  match doi with
  | some d => [.doi d]
  | none =>
    match url with
    | some u =>
      if isDynamicWeb then
        match accessed with
        | some acc => [.retrieved acc u]
        | none => [.url u]
      else
        [.url u]
    | none => []

/-- APA 7th §10.2 / §10.13: `(Original work published 1920)` or `(Original work recorded 1968)`. -/
def originalWorkSegments (origDate : Option PartialDate) (origTitle : Option WorkTitle)
    (italicOrig : Bool := true) (verb : CleanText := ct "published") : List APASegment :=
  match origDate with
  | none => []
  | some od =>
    let yr := FormatDates.formatPartialYear od
    match origTitle with
    | some ot =>
      let otTxt := renderTitleSentence false ot
      if otTxt.isEmpty then
        [.plain (CleanText.concat [ct " (Original work ", verb, ct " ", yr, ct ")"])]
      else
        [.plain (CleanText.concat [ct " (Original work ", verb, ct " as "]),
         if italicOrig then .italic otTxt else .plain otTxt,
         .plain (CleanText.concat [ct ", ", yr, ct ")"])]
    | none =>
      [.plain (CleanText.concat [ct " (Original work ", verb, ct " ", yr, ct ")"])]

def isAttachingPunct (c : Char) : Bool :=
  isUnicodeWhitespace c || c == ',' || c == ';' || c == '.' || c == ':'

def formatPrefix (pOpt : Option CleanText) : List APASegment :=
  match pOpt with
  | none => []
  | some p =>
    if CleanText.isBlank p then []
    else if p.chars.getLast?.map isUnicodeWhitespace == some true then [.plain p]
    else [.plain (CleanText.append p (ct " "))]

def formatSuffix (sOpt : Option CleanText) : List APASegment :=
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

def joinNamesInText (useAmp : Bool) (names : List CleanText) : CleanText :=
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

def missingDiag (code : String) (msg : String) (id : RecordId) (sev : Severity := .error)
    (hc : isCleanChars code.toList = true := by decide)
    (hm : isCleanChars msg.toList = true := by decide) : Diagnostic :=
  { code := ct code hc, severity := sev, recordId := some id, message := ct msg hm }

end FormatCommon

end CampCite.APA7
