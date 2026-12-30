import CampCite.Core.CleanText
import CampCite.Core.Title
import CampCite.Core.Contributor

namespace CampCite.Core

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
    role := normalizeRole p.role
    isStaticOrder := p.isStaticOrder
    isMononym := p.isMononym }

def normalizeOrg (o : Organisation) : Organisation :=
  { name := Title.trimCollapseClean o.name
    shortName := optTrimNonBlank o.shortName
    parentName := optTrimNonBlank o.parentName }

def normalizeContributor? : Contributor → Option Contributor
  | .person p =>
    let p' := normalizePerson p
    if p'.surname.isEmpty then none else some (.person p')
  | .organisation o =>
    let o' := normalizeOrg o
    if o'.name.isEmpty then none else some (.organisation o')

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

private theorem isCleanChars_reverse_eq (cs : List Char) :
    isCleanChars cs.reverse = isCleanChars cs := by
  simp [isCleanChars, List.all_reverse]

def stripTrailingWhere (pred : Char → Bool) (t : CleanText) : CleanText :=
  let rev := t.chars.reverse.dropWhile pred
  ⟨rev.reverse, by
    rw [isCleanChars_reverse_eq]
    exact Title.isCleanChars_dropWhile pred _ (by rw [isCleanChars_reverse_eq]; exact t.clean)⟩

def stripLeadingSingleDotClean (t : CleanText) : CleanText :=
  ⟨stripLeadingSingleDot t.chars, stripLeadingSingleDot_clean t.chars t.clean⟩

end FormatNormalize

end CampCite.Core
