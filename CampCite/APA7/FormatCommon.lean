import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates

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

def segmentToRuns : APASegment → List TextRun
  | .plain t => [StyledText.plainRun t]
  | .italic t => [StyledText.italicRun t]
  | .doi u => [StyledText.plainRun (CleanText.append (ct " ") u.raw)]
  | .url u => [StyledText.plainRun (CleanText.append (ct " ") u.raw)]
  | .retrieved d u =>
    [StyledText.plainRun
      (CleanText.concat [ct " Retrieved ", FormatDates.formatMonthDayYear d, ct ", from ", u.raw])]

def renderSegments (segs : List APASegment) : StyledText :=
  StyledText.normalize (segs.flatMap segmentToRuns)

def isClosingDoubleQuote (c : Char) : Bool :=
  c == '"' || c == '”'

private def insertBeforeLastClean (ins : Char) (hIns : isForbiddenControl ins = false)
    (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | [] => t
  | last :: initRev =>
    let out := (last :: ins :: initRev).reverse
    ⟨out, by
      have hClean : isCleanChars (last :: initRev) = true := by
        have h1 : isCleanChars t.chars.reverse = true := by
          simpa [isCleanChars, List.all_reverse] using t.clean
        rw [hRev] at h1
        exact h1
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at hClean
      have hInsClean : (!isForbiddenControl ins) = true := by rw [hIns]; rfl
      simp only [out, isCleanChars, List.all_reverse, List.all_cons, hClean.1, hInsClean, hClean.2,
        Bool.and_self]⟩

def stripTrailingDotClean (t : CleanText) : CleanText :=
  match hRev : t.chars.reverse with
  | '.' :: rest =>
    ⟨rest.reverse, by
      have h1 : isCleanChars t.chars.reverse = true := by
        simpa [isCleanChars, List.all_reverse] using t.clean
      rw [hRev] at h1
      simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h1
      simpa [isCleanChars, List.all_reverse] using h1.2⟩
  | _ => t

/-- APA 7th §6.7: place terminal period inside closing double quote, guarding against double periods. -/
def appendPeriodSafe (t : CleanText) : CleanText :=
  match t.chars.reverse with
  | [] => ct "."
  | '.' :: _ | '?' :: _ | '!' :: _ => t
  | q :: prev :: _ =>
    if isClosingDoubleQuote q then
      if prev == '.' || prev == '?' || prev == '!' then t
      else insertBeforeLastClean '.' rfl t
    else CleanText.append t (ct ".")
  | q :: [] =>
    if isClosingDoubleQuote q then insertBeforeLastClean '.' rfl t
    else CleanText.append t (ct ".")

/-- APA 7th §6.7 / §8.14: place in-text comma inside closing double quote (`"Study," 2020`). -/
def appendCommaInsideQuote (t : CleanText) : CleanText :=
  match t.chars.reverse with
  | q :: prev :: _ =>
    if isClosingDoubleQuote q then
      if prev == ',' || prev == '?' || prev == '!' then t
      else insertBeforeLastClean ',' rfl t
    else CleanText.append t (ct ",")
  | _ => CleanText.append t (ct ",")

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
      else if segEndsWithTermPunct (.italic t) then [.italic t]
      else [.italic t, .plain (ct ".")]
    | other => [other]
  | seg :: rest => seg :: appendTerminalPeriodSegs rest

/-- APA 7th §6.17: sentence case capitalizes first word, proper nouns/acronyms, and first word after subtitle punctuation. -/
private def isSubtitleBreak : List Char → Bool
  | [':'] | ['?'] | ['!'] | ['—'] => true
  | _ => false

private def apaMinorWords : List (List Char) :=
  ["a", "an", "and", "as", "at", "but", "by", "for", "in", "nor",
   "of", "on", "or", "per", "the", "to", "up", "via"].map String.toList

private def normalizeToken (tok : TitleToken) : Option TitleToken :=
  match tok with
  | .plainWord w => let w' := Title.trimCollapseClean w; if w'.isEmpty then none else some (.plainWord w')
  | .properNoun w => let w' := Title.trimCollapseClean w; if w'.isEmpty then none else some (.properNoun w')
  | .acronym w => let w' := Title.trimCollapseClean w; if w'.isEmpty then none else some (.acronym w')
  | .quotedSpan w => let w' := Title.trimCollapseClean w; if w'.isEmpty then none else some (.quotedSpan w')
  | .punct p => let p' := Title.trimCollapseClean p; if p'.isEmpty then none else some (.punct p')

private def renderTokAPA (titleCase preserveCase capNow : Bool) (tok : TitleToken) : CleanText :=
  match tok with
  | .plainWord w =>
    if preserveCase then w
    else if titleCase then
      let low := Title.lowerClean w
      if capNow || w.chars.length >= 4 || !apaMinorWords.contains low.chars then
        Title.capitalizeClean w
      else low
    else
      if capNow then Title.capitalizeClean w else Title.lowerClean w
  | .properNoun w | .acronym w | .quotedSpan w | .punct w => w

private def joinTokensAPA (titleCase preserveCase : Bool) (toks : List TitleToken) : CleanText :=
  let rec collect (capNext hasPrev prevOpen : Bool) (revAcc : List CleanText) :
      List TitleToken → List CleanText
    | [] => revAcc
    | tok :: rest =>
      let piece := renderTokAPA titleCase preserveCase capNext tok
      let revAcc' :=
        if hasPrev && Title.needsLeadingSpace prevOpen tok then piece :: ct " " :: revAcc
        else piece :: revAcc
      let nextCap :=
        match tok with
        | .punct p => if isSubtitleBreak p.chars then true else capNext
        | _ => false
      let nextOpen :=
        match tok with
        | .punct p => Title.isOpeningPunct p.chars
        | _ => false
      collect nextCap true nextOpen revAcc' rest
  let revPieces := collect true false false [] (toks.filterMap normalizeToken)
  revPieces.foldl (fun acc x => CleanText.append x acc) CleanText.empty

def renderTitleSentence (preserveCase : Bool) (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (joinTokensAPA false preserveCase wt.tokens)

def renderTitleCase (wt : WorkTitle) : CleanText :=
  if !Title.hasSubstantiveToken wt.tokens then CleanText.empty
  else Title.stripTrailingDanglingClean (joinTokensAPA true false wt.tokens)

def hasUpperAscii (cs : List Char) : Bool :=
  cs.any fun c => 'A' <= c && c <= 'Z'

def capitalizeFirstChar (t : CleanText) : CleanText :=
  match h : t.chars with
  | [] => t
  | c :: cs =>
    if 'a' <= c && c <= 'z' then
      ⟨Title.asciiToUpper c :: cs, by
        have hClean := t.clean
        rw [h] at hClean
        simp only [isCleanChars, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hClean
        have hUp : (!isForbiddenControl (Title.asciiToUpper c)) = true := by
          unfold Title.asciiToUpper
          split <;> first | rfl | (rw [hClean.1]; rfl)
        simp only [isCleanChars, List.all_cons, hUp, hClean.2, Bool.and_self]⟩
    else t

def splitWordsClean (t : CleanText) : List CleanText :=
  let rec go (cur : List Char) (hCur : isCleanChars cur = true) (acc : List CleanText) :
      (cs : List Char) → isCleanChars cs = true → List CleanText
    | [], _ =>
      let acc' := if cur.isEmpty then acc else ⟨cur.reverse, by simpa [isCleanChars, List.all_reverse] using hCur⟩ :: acc
      acc'.reverse
    | c :: rest, hAll =>
      have hSplit : (!isForbiddenControl c) = true ∧ isCleanChars rest = true := by
        simpa only [isCleanChars, List.all_cons, Bool.and_eq_true] using hAll
      if c == ' ' then
        let acc' := if cur.isEmpty then acc else ⟨cur.reverse, by simpa [isCleanChars, List.all_reverse] using hCur⟩ :: acc
        go [] rfl acc' rest hSplit.2
      else
        go (c :: cur) (by simp only [isCleanChars, List.all_cons, hSplit.1, Bool.true_and]; exact hCur) acc rest hSplit.2
  go [] rfl [] t.chars t.clean

def renderContainerTitle (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  let trimmed := stripTrailingDotClean (Title.trimCollapseClean c.text)
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (capNext : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let rendered :=
          if hasUpperAscii w.chars then w
          else
            let low := Title.lowerClean w
            if capNext || w.chars.length >= 4 || !apaMinorWords.contains low.chars then
              capitalizeFirstChar w
            else w
        let nextCap := match w.chars.getLast? with
          | some ':' | some '?' | some '!' | some '—' => true
          | _ => false
        rendered :: mapWords nextCap ws
    CleanText.intercalate (ct " ") (mapWords true words)

private def isAcronymOrMixed (cs : List Char) : Bool :=
  let uppers := cs.filter (fun c => 'A' <= c && c <= 'Z')
  match cs with
  | [] => false
  | c :: rest =>
    uppers.length >= 2 || (rest.any (fun x => 'A' <= x && x <= 'Z') && !('A' <= c && c <= 'Z'))

def renderTextSentence (preserveCase : Bool) (t : CleanText) : CleanText :=
  let trimmed := stripTrailingDotClean (Title.trimCollapseClean t)
  if preserveCase || trimmed.isEmpty then trimmed
  else
    let words := splitWordsClean trimmed
    let rec mapWords (capNext : Bool) : List CleanText → List CleanText
      | [] => []
      | w :: ws =>
        let rendered :=
          if isAcronymOrMixed w.chars then w
          else if capNext then Title.capitalizeClean w
          else Title.lowerClean w
        let nextCap := match w.chars.getLast? with
          | some ':' | some '?' | some '!' | some '—' => true
          | _ => false
        rendered :: mapWords nextCap ws
    CleanText.intercalate (ct " ") (mapWords true words)

def renderContainerSentence (preserveCase : Bool) (c : ContainerTitle) : CleanText :=
  renderTextSentence preserveCase c.text

def personRefNameAPA (p : Person) : CleanText :=
  let p' := Core.FormatNormalize.normalizePerson p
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
  let p' := Core.FormatNormalize.normalizePerson p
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
  | .organisation o => (Core.FormatNormalize.normalizeOrg o).name

def contributorNaturalNameAPA : Contributor → CleanText
  | .person p => personNaturalNameAPA p
  | .organisation o => (Core.FormatNormalize.normalizeOrg o).name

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

/-- APA 7th §9.10: natural-order editors/translators (`E. Editor & F. Editor`; Oxford comma for 3+). -/
def joinNaturalNamesAPA (names : List CleanText) : CleanText :=
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => CleanText.concat [a, ct " & ", b]
  | a :: rest =>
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

def formatRefAuthors (cs : List Contributor) : CleanText :=
  let names := cs.map contributorRefNameAPA |>.filter (fun n => !n.isEmpty)
  let base := joinRefAuthorsAPA names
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

/-- APA 7th §10.2: `(Original work published 1920)` with no trailing period. -/
def originalWorkSegments (origDate : Option PartialDate) (origTitle : Option WorkTitle)
    (italicOrig : Bool := true) : List APASegment :=
  match origDate with
  | none => []
  | some od =>
    let yr := FormatDates.formatPartialYear od
    match origTitle with
    | some ot =>
      let otTxt := renderTitleSentence false ot
      if otTxt.isEmpty then
        [.plain (CleanText.concat [ct " (Original work published ", yr, ct ")"])]
      else
        [.plain (ct " (Original work published as "),
         if italicOrig then .italic otTxt else .plain otTxt,
         .plain (CleanText.concat [ct ", ", yr, ct ")"])]
    | none =>
      [.plain (CleanText.concat [ct " (Original work published ", yr, ct ")"])]

def missingDiag (code : String) (msg : String) (id : RecordId) (sev : Severity := .error)
    (hc : isCleanChars code.toList = true := by decide)
    (hm : isCleanChars msg.toList = true := by decide) : Diagnostic :=
  { code := ct code hc, severity := sev, recordId := some id, message := ct msg hm }

end FormatCommon

end CampCite.APA7
