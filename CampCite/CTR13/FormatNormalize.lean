import CampCite.Core
import CampCite.CTR13.Section

namespace CampCite.CTR13

open CampCite.Core

namespace FormatNormalize

def optTrimNonBlank (v : Option CleanText) : Option CleanText :=
  match v with
  | none => none
  | some t =>
    let t' := Title.trimCollapseClean t
    if t'.isEmpty then none else some t'

def optTrimContainer (c : Option ContainerTitle) : Option ContainerTitle :=
  match c with
  | none => none
  | some ct =>
    let t' := Title.trimCollapseClean ct.text
    if t'.isEmpty then none else some { text := t' }

abbrev isMissingText (v : Option CleanText) : Bool :=
  match v with
  | none => true
  | some t => Title.isBlankClean t

abbrev isMissingContainer (c : Option ContainerTitle) : Bool :=
  match c with
  | none => true
  | some ct => Title.isBlankClean ct.text

def normalizeRole : ContributorRole → ContributorRole
  | .custom lbl => .custom (Title.trimCollapseClean lbl)
  | r => r

def normalizePerson (p : Person) : Person :=
  { surname := Title.trimCollapseClean p.surname
    initials := Title.trimCollapseClean p.initials
    particle := optTrimNonBlank p.particle
    suffix := optTrimNonBlank p.suffix
    role := normalizeRole p.role }

def normalizeOrg (o : Organisation) : Organisation :=
  { name := Title.trimCollapseClean o.name
    shortName := optTrimNonBlank o.shortName }

def normalizeContributor? : Contributor → Option Contributor
  | .person p =>
    let p' := normalizePerson p
    if p'.surname.isEmpty then none else some (.person p')
  | .organisation o =>
    let o' := normalizeOrg o
    if o'.name.isEmpty then none else some (.organisation o')

/-- Normalize whitespace and blank optional text/container fields without dropping creators/editors. -/
def normalizeOptionalFields (r : CTRRecord) : CTRRecord :=
  { r with
    translatedTitle := optTrimNonBlank r.translatedTitle
    containerTitle := optTrimContainer r.containerTitle
    edition := optTrimNonBlank r.edition
    volume := optTrimNonBlank r.volume
    issue := optTrimNonBlank r.issue
    series := optTrimNonBlank r.series
    identifier := optTrimNonBlank r.identifier
    publisher := optTrimNonBlank r.publisher
    translator := optTrimNonBlank r.translator
    originalLanguage := optTrimNonBlank r.originalLanguage
    narrator := optTrimNonBlank r.narrator
    illustrator := optTrimNonBlank r.illustrator
    reprintNote := optTrimNonBlank r.reprintNote
    formatTag := optTrimNonBlank r.formatTag
    medium := optTrimNonBlank r.medium
    recipient := optTrimNonBlank r.recipient
    jurisdiction := optTrimNonBlank r.jurisdiction
    description := optTrimNonBlank r.description
    venue := optTrimNonBlank r.venue
    eventDate := optTrimNonBlank r.eventDate
    collectionName := optTrimNonBlank r.collectionName }

/-- Normalize whitespace and blank optional fields on a `CTRRecord` prior to reference formatting. -/
def normalizeRecord (r : CTRRecord) : CTRRecord :=
  let r' := normalizeOptionalFields r
  { r' with
    creators := r.creators.filterMap normalizeContributor?
    editors := r.editors.filterMap normalizeContributor? }

private def stripLeadingSingleDot (cs : List Char) : List Char :=
  match cs with
  | '.' :: '.' :: rest => '.' :: '.' :: rest
  | '.' :: rest => rest
  | other => other

private theorem stripLeadingSingleDot_clean (cs : List Char) (h : isCleanChars cs = true) :
    isCleanChars (stripLeadingSingleDot cs) = true := by
  unfold stripLeadingSingleDot
  split
  . exact h
  . simp only [isCleanChars, List.all_cons, Bool.and_eq_true] at h
    exact h.2
  . exact h

def stripLeadingSingleDotClean (t : CleanText) : CleanText :=
  ⟨stripLeadingSingleDot t.chars, stripLeadingSingleDot_clean t.chars t.clean⟩

end FormatNormalize

end CampCite.CTR13
