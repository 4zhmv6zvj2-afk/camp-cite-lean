import CampCite.Core
import CampCite.CTR13.Section

namespace CampCite.CTR13

open CampCite.Core

namespace FormatNormalize

abbrev optTrimNonBlank := Core.FormatNormalize.optTrimNonBlank
abbrev optTrimContainer := Core.FormatNormalize.optTrimContainer
abbrev isMissingText := Core.FormatNormalize.isMissingText
abbrev isMissingContainer := Core.FormatNormalize.isMissingContainer
abbrev normalizeRole := Core.FormatNormalize.normalizeRole
abbrev stripLeadingSingleDotClean := Core.FormatNormalize.stripLeadingSingleDotClean

private def isMetaNoiseChar (c : Char) : Bool :=
  c == ',' || c == ':' || c == ';' || isUnicodeWhitespace c

private def isMetaNoiseOrDot (c : Char) : Bool :=
  c == '.' || isMetaNoiseChar c

private def stripDotsRev (keepSingleDot collapseDoubleDot : Bool) : List Char → List Char
  | '.' :: '.' :: '.' :: r => '.' :: '.' :: '.' :: r
  | '.' :: '.' :: r =>
    let u := r.dropWhile isMetaNoiseOrDot
    if collapseDoubleDot then '.' :: u else u
  | '.' :: r =>
    if keepSingleDot then
      match r with
      | c :: _ =>
        if isMetaNoiseChar c then
          if collapseDoubleDot then r.dropWhile isMetaNoiseChar else r.dropWhile isMetaNoiseOrDot
        else '.' :: r
      | [] => []
    else r.dropWhile isMetaNoiseOrDot
  | cs => cs

private theorem stripDotsRev_clean (keepSingleDot collapseDoubleDot : Bool) (cs : List Char)
    (h : isCleanChars cs = true) :
    isCleanChars (stripDotsRev keepSingleDot collapseDoubleDot cs) = true := by
  unfold stripDotsRev
  split
  . exact h
  . simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    have hU := Title.isCleanChars_dropWhile isMetaNoiseOrDot _ h.2.2
    split
    . simp only [isCleanChars, List.all_cons, h.1, Bool.true_and]; exact hU
    . exact hU
  . simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    split
    . split
      . split
        . split
          . exact Title.isCleanChars_dropWhile isMetaNoiseChar _ h.2
          . exact Title.isCleanChars_dropWhile isMetaNoiseOrDot _ h.2
        . simp only [isCleanChars, List.all_cons, h.1, h.2, Bool.and_self]
      . rfl
    . exact Title.isCleanChars_dropWhile isMetaNoiseOrDot _ h.2
  . exact h

private def stripMetaClean (keepSingleDot collapseDoubleDot : Bool) (t : CleanText) : CleanText :=
  let t1 := Core.FormatNormalize.stripTrailingWhere isMetaNoiseChar (Title.trimCollapseClean t)
  ⟨(stripDotsRev keepSingleDot collapseDoubleDot t1.chars.reverse).reverse, by
    rw [Core.FormatNormalize.isCleanChars_reverse_eq]
    exact stripDotsRev_clean keepSingleDot collapseDoubleDot _
      (by rw [Core.FormatNormalize.isCleanChars_reverse_eq]; exact t1.clean)⟩

private def stripMetaKeepSingleDotClean (t : CleanText) : CleanText := stripMetaClean true false t
private def stripMetaCollapseDoubleDotClean (t : CleanText) : CleanText := stripMetaClean true true t
def stripMetaAndDotsClean (t : CleanText) : CleanText := stripMetaClean false false t

private def cleanTextOpt (f : CleanText → CleanText) (v : Option CleanText) : Option CleanText :=
  (optTrimNonBlank v).bind fun t =>
    let t' := f t
    if t'.isEmpty then none else some t'

private def optCleanMeta (v : Option CleanText) : Option CleanText :=
  cleanTextOpt stripMetaKeepSingleDotClean v

private def optCleanMetaNoDot (v : Option CleanText) : Option CleanText :=
  cleanTextOpt stripMetaAndDotsClean v

def optCleanContainer (c : Option ContainerTitle) : Option ContainerTitle :=
  (optTrimContainer c).bind fun ct =>
    let t' := stripMetaAndDotsClean ct.text
    if t'.isEmpty then none else some { text := t' }

def normalizePerson (p : Person) : Person :=
  let p' := Core.FormatNormalize.normalizePerson p
  { p' with
    surname := stripMetaKeepSingleDotClean p'.surname
    initials := stripMetaCollapseDoubleDotClean p'.initials
    particle := optCleanMeta p'.particle
    suffix := optCleanMeta p'.suffix }

def normalizeOrg (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripMetaKeepSingleDotClean o'.name
    shortName := optCleanMeta o'.shortName
    parentName := optCleanMeta o'.parentName }

def normalizeContributor : Contributor → Contributor
  | .person p => .person (normalizePerson p)
  | .organisation o => .organisation (normalizeOrg o)

def normalizeContributor? : Contributor → Option Contributor
  | .person p =>
    let p' := normalizePerson p
    if p'.surname.isEmpty then none else some (.person p')
  | .organisation o =>
    let o' := normalizeOrg o
    if o'.name.isEmpty then none else some (.organisation o')

/-- Normalize whitespace and trailing metadata noise on optional fields without dropping creators/editors. -/
def normalizeOptionalFields (r : CTRRecord) : CTRRecord :=
  { r with
    translatedTitle := optCleanMeta r.translatedTitle
    containerTitle := optCleanContainer r.containerTitle
    edition := optCleanMeta r.edition
    volume := optCleanMetaNoDot r.volume
    issue := optCleanMetaNoDot r.issue
    series := optCleanMeta r.series
    identifier := optCleanMeta r.identifier
    publisher := optCleanMeta r.publisher
    translator := optCleanMeta r.translator
    originalLanguage := optCleanMeta r.originalLanguage
    narrator := optCleanMeta r.narrator
    illustrator := optCleanMeta r.illustrator
    reprintNote := optCleanMeta r.reprintNote
    formatTag := optCleanMeta r.formatTag
    medium := optCleanMeta r.medium
    recipient := optCleanMeta r.recipient
    jurisdiction := optCleanMeta r.jurisdiction
    description := optCleanMeta r.description
    venue := optCleanMeta r.venue
    eventDate := optCleanMeta r.eventDate
    collectionName := optCleanMeta r.collectionName }

/-- Normalize whitespace and blank optional fields on a `CTRRecord` prior to reference formatting. -/
def normalizeRecord (r : CTRRecord) : CTRRecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap normalizeContributor?
    editors := r.editors.filterMap normalizeContributor? }

end FormatNormalize

end CampCite.CTR13
