import CampCite.Core
import CampCite.Chicago18.Section
import CampCite.Chicago18.FormatText

namespace CampCite.Chicago18.FormatNames

open CampCite.Core
open CampCite.Chicago18.FormatText

def normalizePersonChicago (p : Person) : Person :=
  { surname := stripTrailingCommasClean (Title.trimCollapseClean p.surname)
    initials := stripTrailingCommasClean (Title.trimCollapseClean p.initials)
    givenName := (Core.FormatNormalize.optTrimNonBlank p.givenName).map stripTrailingCommasClean
    particle := Core.FormatNormalize.optTrimNonBlank p.particle
    suffix := Core.FormatNormalize.optTrimNonBlank p.suffix
    role := p.role
    isStaticOrder := p.isStaticOrder
    isMononym := p.isMononym }

def normalizeOrgChicago (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripTrailingCommasClean o'.name
    parentName := o'.parentName.map stripTrailingCommasClean }

def personGivenOrInitials (p : Person) : CleanText :=
  let p' := normalizePersonChicago p
  match p'.givenName with
  | some g => if g.isEmpty then p'.initials else g
  | none => p'.initials

def personNormalOrder (p : Person) : CleanText :=
  let p' := normalizePersonChicago p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let gi := personGivenOrInitials p'
    let base :=
      if gi.isEmpty then p'.surname
      else if p'.surname.isEmpty then gi
      else concatCleanLinear [p'.surname, ct " ", gi]
    match p'.suffix with
    | none => base
    | some suf => concatCleanLinear [base, ct ", ", suf]
  else
    let gi := personGivenOrInitials p'
    let coreParts :=
      ([if gi.isEmpty then none else some gi,
        p'.particle,
        if p'.surname.isEmpty then none else some p'.surname]).filterMap id
    let base := intercalateCleanLinear (ct " ") coreParts
    match p'.suffix with
    | none => base
    | some suf =>
      if base.isEmpty then suf
      else concatCleanLinear [base, ct ", ", suf]

def personInvertedOrder (p : Person) : CleanText :=
  let p' := normalizePersonChicago p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then personNormalOrder p'
  else
    let gi := personGivenOrInitials p'
    let base :=
      if p'.surname.isEmpty then gi
      else if gi.isEmpty then p'.surname
      else concatCleanLinear [p'.surname, ct ", ", gi]
    let withPart := match p'.particle with
      | none => base
      | some part =>
        if base.isEmpty then part
        else concatCleanLinear [base, ct " ", part]
    match p'.suffix with
    | none => withPart
    | some suf =>
      if withPart.isEmpty then suf
      else concatCleanLinear [withPart, ct ", ", suf]

def personShortSurname (p : Person) : CleanText :=
  stripTrailingCommasClean (Title.trimCollapseClean p.surname)

def contributorNormal : Contributor → CleanText
  | .person p => personNormalOrder p
  | .organisation o => (normalizeOrgChicago o).name

def contributorInverted : Contributor → CleanText
  | .person p => personInvertedOrder p
  | .organisation o => (normalizeOrgChicago o).name

def contributorShort : Contributor → CleanText
  | .person p => personShortSurname p
  | .organisation o => (normalizeOrgChicago o).name

/-- CMOS 18th §13.28: notes & AD in-text list 1–2 authors in full; 3+ use first author + ` et al.`. -/
def joinNoteOrInTextNames (hasEtAl : Bool) (names : List CleanText) : CleanText :=
  let items := names.filter (fun n => !n.isEmpty)
  match items with
  | [] => CleanText.empty
  | [a] => if hasEtAl then CleanText.append a (ct " et al.") else a
  | [a, b] =>
    if hasEtAl then CleanText.append a (ct " et al.")
    else concatCleanLinear [a, ct " and ", b]
  | a :: _ => CleanText.append a (ct " et al.")

def formatNoteAuthors (hasEtAl : Bool) (cs : List Contributor) : CleanText :=
  joinNoteOrInTextNames hasEtAl (cs.map contributorNormal)

def formatShortAuthors (hasEtAl : Bool) (cs : List Contributor) : CleanText :=
  joinNoteOrInTextNames hasEtAl (cs.map contributorShort)

private def hasCommaInText (t : CleanText) : Bool :=
  t.chars.contains ','

/-- CMOS 18th §13.28: bibliography & AD reference list list 1–6 in full; 7+ use first 3 + `, et al.`. -/
def formatBibAuthors (hasEtAl : Bool) (cs : List Contributor) : CleanText :=
  let nonEmpty := cs.filter (fun c => !(contributorNormal c).isEmpty)
  match nonEmpty with
  | [] => CleanText.empty
  | [c1] =>
    let n1 := contributorInverted c1
    if hasEtAl then concatCleanLinear [n1, ct ", et al."] else n1
  | [c1, c2] =>
    let n1 := contributorInverted c1
    let n2 := contributorNormal c2
    if hasEtAl then concatCleanLinear [n1, ct ", ", n2, ct ", et al."]
    else if hasCommaInText n1 then concatCleanLinear [n1, ct ", and ", n2]
    else concatCleanLinear [n1, ct " and ", n2]
  | c1 :: rest =>
    let n1 := contributorInverted c1
    let normRest := rest.map contributorNormal
    let total := 1 + normRest.length
    if hasEtAl || total >= 7 then
      let shown := n1 :: normRest.take 2
      concatCleanLinear [intercalateCleanLinear (ct ", ") shown, ct ", et al."]
    else
      match normRest.reverse with
      | [] => n1
      | last :: revMid =>
        let headParts := n1 :: revMid.reverse
        concatCleanLinear [intercalateCleanLinear (ct ", ") headParts, ct ", and ", last]

def joinSecondaryNormalNames (bibMode : Bool) (names : List CleanText) : CleanText :=
  let items := names.filter (fun n => !n.isEmpty)
  if !bibMode then
    joinNoteOrInTextNames false items
  else
    match items with
    | [] => CleanText.empty
    | [a] => a
    | [a, b] => concatCleanLinear [a, ct " and ", b]
    | _ =>
      if items.length >= 7 then
        concatCleanLinear [intercalateCleanLinear (ct ", ") (items.take 3), ct ", et al."]
      else
        match items.reverse with
        | [] => CleanText.empty
        | [a] => a
        | last :: revInit =>
          concatCleanLinear [intercalateCleanLinear (ct ", ") revInit.reverse, ct ", and ", last]

def formatSecondaryNormalNames (bibMode : Bool) (cs : List Contributor) : CleanText :=
  joinSecondaryNormalNames bibMode (cs.map contributorNormal)

def formatLeadEditorsNote (hasEtAl : Bool) (eds : List Contributor) : CleanText :=
  let names := formatNoteAuthors hasEtAl eds
  if names.isEmpty then CleanText.empty
  else
    let nonEmpty := eds.filter (fun c => !(contributorNormal c).isEmpty)
    let lbl := if nonEmpty.length == 1 && !hasEtAl then ct ", ed." else ct ", eds."
    CleanText.append names lbl

def formatLeadEditorsBib (hasEtAl : Bool) (eds : List Contributor) : CleanText :=
  let names := formatBibAuthors hasEtAl eds
  if names.isEmpty then CleanText.empty
  else
    let nonEmpty := eds.filter (fun c => !(contributorNormal c).isEmpty)
    let lbl := if nonEmpty.length == 1 && !hasEtAl then ct ", ed." else ct ", eds."
    CleanText.append names lbl

def formatPostEdTransNote (eds trs : List Contributor) : Option CleanText :=
  let edNames := (eds.map contributorNormal).filter (fun n => !n.isEmpty)
  let trNames := (trs.map contributorNormal).filter (fun n => !n.isEmpty)
  if !edNames.isEmpty && edNames == trNames then
    some (CleanText.append (ct "ed. and trans. ") (joinNoteOrInTextNames false edNames))
  else
    let edPart := if edNames.isEmpty then none
      else some (CleanText.append (ct "ed. ") (joinNoteOrInTextNames false edNames))
    let trPart := if trNames.isEmpty then none
      else some (CleanText.append (ct "trans. ") (joinNoteOrInTextNames false trNames))
    match edPart, trPart with
    | some e, some t => some (concatCleanLinear [e, ct ", ", t])
    | some e, none => some e
    | none, some t => some t
    | none, none => none

def formatPostEdTransBib (capitalize : Bool) (eds trs : List Contributor) : Option CleanText :=
  let edNames := (eds.map contributorNormal).filter (fun n => !n.isEmpty)
  let trNames := (trs.map contributorNormal).filter (fun n => !n.isEmpty)
  if !edNames.isEmpty && edNames == trNames then
    let pfx := if capitalize then ct "Edited and translated by " else ct "edited and translated by "
    some (CleanText.append pfx (joinSecondaryNormalNames true edNames))
  else
    let edPart := if edNames.isEmpty then none
      else
        let pfx := if capitalize then ct "Edited by " else ct "edited by "
        some (CleanText.append pfx (joinSecondaryNormalNames true edNames))
    let trPart := if trNames.isEmpty then none
      else
        let pfx := if capitalize then ct "Translated by " else ct "translated by "
        some (CleanText.append pfx (joinSecondaryNormalNames true trNames))
    match edPart, trPart with
    | some e, some t =>
      let sep := if capitalize then ct ". " else ct ", "
      some (concatCleanLinear [e, sep, t])
    | some e, none => some e
    | none, some t => some t
    | none, none => none

def effectiveLeadContributors (r : Chicago18Record) : List Contributor × Bool :=
  if !r.creators.isEmpty then (r.creators, false)
  else if !r.editors.isEmpty then (r.editors, true)
  else if !r.translators.isEmpty then (r.translators, false)
  else ([], false)

end CampCite.Chicago18.FormatNames
