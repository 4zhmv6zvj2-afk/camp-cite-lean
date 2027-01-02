import CampCite.Core
import CampCite.MLA9.Section
import CampCite.MLA9.FormatText

namespace CampCite.MLA9.Ch05_Authors

open CampCite.Core
open CampCite.MLA9.FormatText

/-- Three em-dashes (`U+2014` × 3) per MLA 9th §§5.126–5.129. -/
def threeEmDashClean : CleanText :=
  ct "———"

def normalizePersonMLA (p : Person) : Person :=
  { surname := stripTrailingNoise (Title.trimCollapseClean p.surname)
    initials := stripTrailingNoise (Title.trimCollapseClean p.initials)
    givenName := cleanOptText p.givenName
    particle := cleanOptText p.particle
    suffix := cleanOptText p.suffix
    role := p.role
    isStaticOrder := p.isStaticOrder
    isMononym := p.isMononym }

def normalizeOrgMLA (o : Organisation) : Organisation :=
  let o' := Core.FormatNormalize.normalizeOrg o
  { o' with
    name := stripTrailingNoise o'.name
    shortName := o'.shortName.map stripTrailingNoise
    parentName := o'.parentName.map stripTrailingNoise }

/-- Full given name when present, falling back to initials when `givenName = none`. -/
def personGivenOrInitials (p : Person) : CleanText :=
  match p.givenName with
  | some g => if !CleanText.isBlank g then g else p.initials
  | none => p.initials

def personInvertedMLA (p : Person) : CleanText :=
  let p' := normalizePersonMLA p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let given := personGivenOrInitials p'
    let base :=
      if given.isEmpty then p'.surname
      else if p'.surname.isEmpty then given
      else concatCleanLinear [p'.surname, ct " ", given]
    match p'.suffix with
    | none => base
    | some suf => concatCleanLinear [base, ct ", ", suf]
  else
    let given := personGivenOrInitials p'
    let base :=
      if p'.surname.isEmpty then given
      else if given.isEmpty then p'.surname
      else concatCleanLinear [p'.surname, ct ", ", given]
    let withPart :=
      match p'.particle with
      | none => base
      | some part =>
        if base.isEmpty then part
        else concatCleanLinear [base, ct " ", part]
    match p'.suffix with
    | none => withPart
    | some suf =>
      if withPart.isEmpty then suf
      else concatCleanLinear [withPart, ct ", ", suf]

def personNormalMLA (p : Person) : CleanText :=
  let p' := normalizePersonMLA p
  if p'.isMononym then p'.surname
  else if p'.isStaticOrder then
    let given := personGivenOrInitials p'
    let base :=
      if given.isEmpty then p'.surname
      else if p'.surname.isEmpty then given
      else concatCleanLinear [p'.surname, ct " ", given]
    match p'.suffix with
    | none => base
    | some suf => concatCleanLinear [base, ct ", ", suf]
  else
    let given := personGivenOrInitials p'
    let nameParts :=
      ([if given.isEmpty then none else some given,
        p'.particle,
        if p'.surname.isEmpty then none else some p'.surname]).filterMap id
    let base := intercalateCleanLinear (ct " ") nameParts
    match p'.suffix with
    | none => base
    | some suf =>
      if base.isEmpty then suf
      else concatCleanLinear [base, ct ", ", suf]

def orgDisplayMLA (o : Organisation) : CleanText :=
  let o' := normalizeOrgMLA o
  match o'.parentName with
  | some par =>
    if par.isEmpty then o'.name
    else if o'.name.isEmpty then par
    else concatCleanLinear [par, ct ", ", o'.name]
  | none => o'.name

def contributorInvertedMLA : Contributor → CleanText
  | .person p => personInvertedMLA p
  | .organisation o => orgDisplayMLA o

def contributorNormalMLA : Contributor → CleanText
  | .person p => personNormalMLA p
  | .organisation o => orgDisplayMLA o

def normalizeHandle (h : CleanText) : CleanText :=
  let trimmed := Title.trimCollapseClean h
  let body := trimmed.chars.dropWhile (fun c => c == '@')
  match CleanText.ofChars? body with
  | some b =>
    if b.isEmpty then CleanText.empty
    else CleanText.append (ct "@") b
  | none => CleanText.empty

def setRoleIfAuthor (role : ContributorRole) : Contributor → Contributor
  | .person p =>
    if p.role == .author then .person { p with role := role }
    else .person p
  | .organisation o => .organisation o

/-- Authors in Element 1; for edited books without `creators`, promote `editors`. -/
def effectiveAuthors (r : MLARecord) : List Contributor :=
  if !r.creators.isEmpty then r.creators
  else if r.mlaSection == .ch05_100_book && !r.editors.isEmpty then
    r.editors.map (setRoleIfAuthor .editor)
  else []

def editorsPromotedToAuthor (r : MLARecord) : Bool :=
  r.creators.isEmpty && r.mlaSection == .ch05_100_book && !r.editors.isEmpty

inductive MLAAuthorId where
  | person (surname : List Char) (givenTxt : List Char) (particle : List Char)
      (suffix : List Char) (isStatic : Bool) (isMononym : Bool)
  | organisation (name : List Char) (parent : List Char)
  | handle (text : List Char)
  deriving DecidableEq, Repr

structure MLAAuthorGroupKey where
  authors : List MLAAuthorId
  hasEtAl : Bool
  deriving DecidableEq, Repr

def contributorAuthorId : Contributor → MLAAuthorId
  | .person p =>
    let p' := normalizePersonMLA p
    .person
      (foldSortChars p'.surname.chars)
      (foldSortChars (personGivenOrInitials p').chars)
      (match p'.particle with | some x => foldSortChars x.chars | none => [])
      (match p'.suffix with | some x => foldSortChars x.chars | none => [])
      p'.isStaticOrder
      p'.isMononym
  | .organisation o =>
    let o' := normalizeOrgMLA o
    .organisation
      (foldTitleSortChars o'.name.chars)
      (match o'.parentName with | some x => foldTitleSortChars x.chars | none => [])

def effectiveAuthorKey (r : MLARecord) : Option MLAAuthorGroupKey :=
  let auths := effectiveAuthors r
  if !auths.isEmpty then
    some { authors := auths.map contributorAuthorId, hasEtAl := r.hasEtAl }
  else if r.mlaSection == .ch05_100_social then
    match r.handle with
    | some h =>
      let nh := normalizeHandle h
      if nh.isEmpty then none
      else some { authors := [.handle (foldSortChars nh.chars)], hasEtAl := false }
    | none => none
  else none

def sameOrgEntity (a b : CleanText) : Bool :=
  let ka := foldTitleSortChars (stripTrailingDotsAndNoise a).chars
  let kb := foldTitleSortChars (stripTrailingDotsAndNoise b).chars
  !ka.isEmpty && ka == kb

/-- MLA 9th §5.19: omit publisher when corporate author equals publisher. -/
def isCorporateAuthorSameAsPublisher (r : MLARecord) (pub : CleanText) : Bool :=
  match effectiveAuthors r with
  | [.organisation o] =>
    let o' := normalizeOrgMLA o
    sameOrgEntity o'.name pub || sameOrgEntity (orgDisplayMLA o') pub
  | _ => false

def roleSuffixMLA (isPlural : Bool) : ContributorRole → Option CleanText
  | .author => none
  | .editor => some (if isPlural then ct ", editors" else ct ", editor")
  | .translator => some (if isPlural then ct ", translators" else ct ", translator")
  | .compiler => some (if isPlural then ct ", compilers" else ct ", compiler")
  | .illustrator => some (if isPlural then ct ", illustrators" else ct ", illustrator")
  | .narrator => some (if isPlural then ct ", narrators" else ct ", narrator")
  | .custom lbl =>
    let clean := stripTrailingNoise (Title.trimCollapseClean lbl)
    if clean.isEmpty then none else some (CleanText.append (ct ", ") clean)

private def leadRole (cs : List Contributor) : ContributorRole :=
  match cs with
  | .person p :: _ => p.role
  | _ => .author

private def allSameNonAuthorRole (cs : List Contributor) : Option ContributorRole :=
  match leadRole cs with
  | .author => none
  | role =>
    let ok := cs.all fun c =>
      match c with
      | .person p => p.role == role
      | .organisation _ => false
    if ok then some role else none

def formatAuthorElement (useThreeEmDash : Bool) (r : MLARecord) : Option CleanText :=
  let auths := effectiveAuthors r
  if auths.isEmpty then
    if r.mlaSection == .ch05_100_social then
      r.handle.bind fun h =>
        let nh := normalizeHandle h
        if nh.isEmpty then none
        else some (if useThreeEmDash then threeEmDashClean else nh)
    else none
  else
    let isPlural := r.hasEtAl || auths.length >= 2
    let roleOpt := allSameNonAuthorRole auths
    let roleSuf := match roleOpt with
      | some role => (roleSuffixMLA isPlural role).getD CleanText.empty
      | none => CleanText.empty
    if useThreeEmDash then
      some (CleanText.append threeEmDashClean roleSuf)
    else
      let base :=
        match auths with
        | [] => CleanText.empty
        | [a] =>
          let n1 := contributorInvertedMLA a
          if r.hasEtAl then concatCleanLinear [n1, ct ", et al."]
          else n1
        | [a, b] =>
          let n1 := contributorInvertedMLA a
          if r.hasEtAl then concatCleanLinear [n1, ct ", et al."]
          else concatCleanLinear [n1, ct ", and ", contributorNormalMLA b]
        | a :: _ =>
          concatCleanLinear [contributorInvertedMLA a, ct ", et al."]
      if base.isEmpty then none
      else
        let withHandle :=
          if r.mlaSection == .ch05_100_social then
            match r.handle with
            | some h =>
              let nh := normalizeHandle h
              if nh.isEmpty then base
              else concatCleanLinear [base, ct " [", nh, ct "]"]
            | none => base
          else base
        some (CleanText.append withHandle roleSuf)

private def contributorRoleVerb (role : ContributorRole) : CleanText :=
  match role with
  | .author => ct "by"
  | .editor => ct "edited by"
  | .translator => ct "translated by"
  | .compiler => ct "compiled by"
  | .illustrator => ct "illustrated by"
  | .narrator => ct "narrated by"
  | .custom lbl =>
    let clean := stripTrailingNoise (Title.trimCollapseClean lbl)
    if clean.isEmpty then ct "by"
    else
      let low := clean.chars.map Title.asciiToLower
      if containsSublist low " by".toList || low == "by".toList then clean
      else CleanText.append clean (ct " by")

private def contributorRoleOf : Contributor → ContributorRole
  | .person p => p.role
  | .organisation _ => .author

private def groupByRole : List Contributor → List (ContributorRole × List Contributor)
  | [] => []
  | c :: rest =>
    let r0 := contributorRoleOf c
    let rec go (curRole : ContributorRole) (acc : List Contributor) :
        List Contributor → List (ContributorRole × List Contributor)
      | [] => [(curRole, acc.reverse)]
      | x :: xs =>
        let rx := contributorRoleOf x
        if rx == curRole then go curRole (x :: acc) xs
        else (curRole, acc.reverse) :: go rx [x] xs
    go r0 [c] rest

private def joinNormalNames (cs : List Contributor) : CleanText :=
  let names := cs.map contributorNormalMLA |>.filter (fun n => !n.isEmpty)
  match names with
  | [] => CleanText.empty
  | [a] => a
  | [a, b] => concatCleanLinear [a, ct " and ", b]
  | a :: _ => concatCleanLinear [a, ct ", et al."]

/-- MLA 9th §§5.38–5.44: Element 4 (Other Contributors), capitalized when opening after a period. -/
def formatOtherContributors (capitalizeFirst : Bool) (cs : List Contributor) : List CleanText :=
  let groups := groupByRole cs
  let rec go (isFirst : Bool) : List (ContributorRole × List Contributor) → List CleanText
    | [] => []
    | (role, members) :: rest =>
      let names := joinNormalNames members
      if names.isEmpty then go isFirst rest
      else
        let verb := contributorRoleVerb role
        let phrase := concatCleanLinear [verb, ct " ", names]
        let formatted := if isFirst && capitalizeFirst then capitalizeFirstAsciiClean phrase else phrase
        formatted :: go false rest
  go true groups

end CampCite.MLA9.Ch05_Authors
