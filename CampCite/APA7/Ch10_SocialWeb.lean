import CampCite.Core
import CampCite.APA7.Section
import CampCite.APA7.FormatDates
import CampCite.APA7.FormatCommon
import CampCite.APA7.FormatMeta
import CampCite.APA7.Ch10_Books

namespace CampCite.APA7.Ch10_SocialWeb

open CampCite.Core
open CampCite.APA7.FormatCommon
open CampCite.APA7.FormatMeta

def isEmojiBase (c : Char) : Bool :=
  let n := c.toNat
  (0x1F300 <= n && n <= 0x1FAFF) ||
  (0x2600 <= n && n <= 0x27BF) ||
  (0x2300 <= n && n <= 0x23FF) ||
  (0x2B05 <= n && n <= 0x2B55) ||
  (0x1F100 <= n && n <= 0x1F1FF)

def isKeycapBase (c : Char) : Bool :=
  ('0' <= c && c <= '9') || c == '#' || c == '*'

def startsKeycap (c : Char) (rest : List Char) : Bool :=
  isKeycapBase c &&
  match rest with
  | m1 :: m2 :: _ => m1.toNat == 0xFE0F && m2.toNat == 0x20E3
  | m1 :: _ => m1.toNat == 0x20E3
  | [] => false

def isEmojiMod (c : Char) : Bool :=
  let n := c.toNat
  n == 0xFE0F || n == 0x20E3 || (0x1F3FB <= n && n <= 0x1F3FF) || n == 0x200D

private def isEmojiAt (inEmoji : Bool) (c : Char) (rest : List Char) : Bool :=
  isEmojiBase c || startsKeycap c rest || (inEmoji && isEmojiMod c)

def estEmojiSplitTransitions (initInEmoji hasPrev : Bool) (cs : List Char) :
    Bool × Bool × Nat :=
  let rec go (inEm prev : Bool) (splits : Nat) : List Char → Bool × Bool × Nat
    | [] => (inEm, prev, splits)
    | c :: rest =>
      let curEm := isEmojiAt inEm c rest
      let splits' := if prev && curEm != inEm then splits + 1 else splits
      go curEm true splits' rest
  go initInEmoji hasPrev 0 cs

/-- APA 7th §10.15: keep emoji codepoint runs upright `.plain` inside italic social media text. -/
def italicPreservingEmojis (t : CleanText) : List APASegment :=
  let rec go (inEmoji : Bool) (cur : List Char) (hCur : isCleanChars cur = true)
      (acc : List APASegment) : (cs : List Char) → isCleanChars cs = true → List APASegment
    | [], _ =>
      let finalAcc :=
        if cur.isEmpty then acc
        else
          let txt : CleanText := ⟨cur.reverse, by rw [isCleanChars_reverse_eq]; exact hCur⟩
          (if inEmoji then APASegment.plain txt else APASegment.italic txt) :: acc
      finalAcc.reverse
    | c :: rest, hAll =>
      have hSplit : (!isForbiddenControl c) = true ∧ isCleanChars rest = true := by
        simpa only [isCleanChars, List.all_cons, Bool.and_eq_true] using hAll
      let cIsEmoji := isEmojiAt inEmoji c rest
      if cur.isEmpty then
        go cIsEmoji [c] (by simp only [isCleanChars, List.all_cons, hSplit.1]; rfl) acc rest hSplit.2
      else if cIsEmoji == inEmoji then
        go inEmoji (c :: cur) (by simp only [isCleanChars, List.all_cons, hSplit.1, Bool.true_and]; exact hCur) acc rest hSplit.2
      else
        let flushTxt : CleanText := ⟨cur.reverse, by rw [isCleanChars_reverse_eq]; exact hCur⟩
        let seg := if inEmoji then APASegment.plain flushTxt else APASegment.italic flushTxt
        go cIsEmoji [c] (by simp only [isCleanChars, List.all_cons, hSplit.1]; rfl) (seg :: acc) rest hSplit.2
  go false [] rfl [] t.chars t.clean

private def removeFirstMatchRev (pred : Char → Bool) : List Char → List Char
  | [] => []
  | c :: rest => if pred c then rest else c :: removeFirstMatchRev pred rest

private theorem removeFirstMatchRev_clean (pred : Char → Bool) (cs : List Char)
    (h : isCleanChars cs = true) : isCleanChars (removeFirstMatchRev pred cs) = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    unfold removeFirstMatchRev
    cases pred c
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, isCleanChars, List.all_cons, h.1, Bool.true_and]
      exact ih h.2
    case true =>
      exact h.2

private def stripTrailingTruncPunct (t : CleanText) : CleanText :=
  let pred := fun c => Title.isDanglingEndPunct c || isUnicodeWhitespace c || c == '—'
  let rev := t.chars.reverse.dropWhile pred
  match CleanText.ofChars? rev.reverse with
  | some c => c
  | none => t

private def stripUnclosedQuotesAtTrunc (t : CleanText) : CleanText :=
  let straightCount := t.chars.foldl (fun n c => if c == '"' then n + 1 else n) 0
  let t1 : CleanText :=
    if straightCount % 2 == 1 then
      ⟨(removeFirstMatchRev (fun c => c == '"') t.chars.reverse).reverse, by
        rw [isCleanChars_reverse_eq]
        exact removeFirstMatchRev_clean _ _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩
    else t
  let openCurly := t1.chars.foldl (fun n c => if c == '“' then n + 1 else n) 0
  let closeCurly := t1.chars.foldl (fun n c => if c == '”' then n + 1 else n) 0
  if openCurly > closeCurly then
    ⟨(removeFirstMatchRev (fun c => c == '“') t1.chars.reverse).reverse, by
      rw [isCleanChars_reverse_eq]
      exact removeFirstMatchRev_clean _ _ (by rw [isCleanChars_reverse_eq]; exact t1.clean)⟩
  else t1

/-- APA 7th §10.15: truncate social media post text to first 20 words (em dash counts as boundary) without ellipsis. -/
def truncateWordsClean (maxWords : Nat) (t : CleanText) : CleanText :=
  let isDelim (c : Char) : Bool := isUnicodeWhitespace c || c == '—'
  let rec go (inWord : Bool) (count : Nat) (revAcc : List Char) : List Char → Option (List Char)
    | [] => none
    | c :: rest =>
      if isDelim c then
        go false count (c :: revAcc) rest
      else if !inWord then
        if count >= maxWords then some revAcc.reverse
        else go true (count + 1) (c :: revAcc) rest
      else
        go true count (c :: revAcc) rest
  match go false 0 [] t.chars with
  | none => t
  | some prefixChars =>
    let cut := (CleanText.ofChars? prefixChars).getD t
    stripTrailingTruncPunct (stripUnclosedQuotesAtTrunc (stripTrailingTruncPunct cut))

/-- APA 7th §10.15 social media post. -/
def formatSocial (r : APARecord) (suffix : Option Char) : List APASegment :=
  let dateParen := CleanText.concat [ct "(", FormatDates.formatRefDate r.apaSection r.date suffix r.isOngoing, ct ")."]
  let rawPost := stripTrailingDotClean (collapseTerminalPunctClean (truncateWordsClean 20 (renderTitleSentence true r.title)))
  let postSegs : List APASegment :=
    let textSegs := if rawPost.isEmpty then [] else italicPreservingEmojis rawPost
    let tb := CleanText.concat
      [translatedTitleText r, stackedBracketsText r.descriptors r.genre (some (ct "Post"))]
    let tbClean : CleanText :=
      if textSegs.isEmpty then stripLeadingSpaceClean tb else tb
    let tbSeg : List APASegment := if tbClean.isEmpty then [] else [.plain tbClean]
    if textSegs.isEmpty && tbSeg.isEmpty then []
    else titleWithSuffixSegs textSegs tbSeg
  let handleOpt := r.handle.bind (normalizeHandleForRecordAPA? r)
  let cs := r.creators.filterMap Core.FormatNormalize.normalizeContributor?
  let head : List APASegment :=
    if !cs.isEmpty then
      let authStr := formatRefAuthors cs r.hasEtAl
      let authTerm := match handleOpt with
        | some h => CleanText.concat [authStr, ct " [", h, ct "]."]
        | none => appendPeriodSafe authStr
      if postSegs.isEmpty then [.plain (CleanText.concat [authTerm, ct " ", dateParen])]
      else [.plain (CleanText.concat [authTerm, ct " ", dateParen, ct " "])] ++ postSegs
    else match handleOpt with
      | some h =>
        let hTerm := appendPeriodSafe h
        if postSegs.isEmpty then [.plain (CleanText.concat [hTerm, ct " ", dateParen])]
        else [.plain (CleanText.concat [hTerm, ct " ", dateParen, ct " "])] ++ postSegs
      | none =>
        if postSegs.isEmpty then [.plain dateParen]
        else postSegs ++ [.plain (CleanText.append (ct " ") dateParen)]
  let platOpt := match r.containerTitle with | some c => some c.text | none => r.publisher
  let platPart := publisherSegs r platOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  head ++ platPart ++ avail

/-- APA 7th §10.16 webpage: promotes publisher when creatorless, omits duplicate site name, dynamic Retrieved. -/
def formatWebpage (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let tb := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [.italic titleTxt] tbSeg
  let head := formatAuthorDateHead r suffix titleSegs
  let siteOpt := match r.containerTitle with | some c => some c.text | none => r.publisher
  let sitePart := publisherSegs r siteOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle true
  head ++ sitePart ++ avail ++ orig

/-- General APA 7th Ch. 9 fallback formatting supplied fields cleanly without inventing metadata. -/
def formatOther (r : APARecord) (suffix : Option Char) : List APASegment :=
  let titleTxt := renderTitleSentence r.titlePreserveCase r.title
  let standalone := r.containerTitle.isNone
  let titleSegs : List APASegment :=
    if titleTxt.isEmpty then []
    else
      let mainSeg : APASegment := if standalone then .italic titleTxt else .plain titleTxt
      let parenSeg : List APASegment :=
        if standalone then
          match Ch10_Books.bookParenthetical r (!r.creators.isEmpty) with
          | some p => [.plain (CleanText.concat [ct " (", p, ct ")"])]
          | none => []
        else translatorsParenSeg r
      let tb := CleanText.concat [translatedTitleText r, stackedBracketsText r.descriptors r.genre]
      let tbSeg : List APASegment := if tb.isEmpty then [] else [.plain tb]
      titleWithSuffixSegs [mainSeg] (parenSeg ++ tbSeg)
  let head := formatAuthorDateHead r suffix titleSegs
  let bodyPart : List APASegment :=
    match r.containerTitle with
    | some _ =>
      if !r.editors.isEmpty then
        let src := bookChapterSourceBlock r
        let srcPart := if src.isEmpty then [] else [.plain (ct " ")] ++ src
        let pubOpt := match r.publisher with | some p => some p | none => r.institution
        srcPart ++ publisherSegs r pubOpt
      else
        let src := journalSourceBlock r
        if src.isEmpty then [] else [.plain (ct " ")] ++ src
    | none =>
      let pubOpt := match r.publisher with | some p => some p | none => r.institution
      publisherSegs r pubOpt
  let avail := availabilitySegments r.doi r.url r.accessedDate r.isDynamicWeb
  let orig := originalWorkSegments r.originalDate r.originalTitle standalone
  head ++ bodyPart ++ avail ++ orig

def diagnoseSocial (r : APARecord) : List Diagnostic :=
  let dUrl :=
    if r.url.isNone && r.doi.isNone then
      [missingDiag "EPHEMERAL_SOCIAL_NO_URL"
        "Social media post should include a direct URL for retrieval." r.id .warning]
    else []
  let dTitle :=
    if r.title.isEmpty && r.descriptors.isEmpty && r.genre.isNone then
      [missingDiag "MISSING_TITLE" "Social media post requires post text or bracketed descriptor." r.id]
    else []
  dTitle ++ dUrl

def diagnoseWebOrOther (r : APARecord) : List Diagnostic :=
  let dTitle :=
    if r.title.isEmpty then
      [missingDiag "MISSING_TITLE" "Required work title is missing." r.id]
    else []
  let dFallback :=
    if r.apaSection == .ch09_other then
      [missingDiag "GENERIC_FALLBACK_USED"
        "Formatted using the generic APA 7th fallback because no specific source template matched; verify against the style guide."
        r.id .warning]
    else []
  dTitle ++ dFallback

end CampCite.APA7.Ch10_SocialWeb
