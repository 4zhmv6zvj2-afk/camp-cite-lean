import Lean

open Lean

namespace AuditAxioms

private def allowedAxioms : Array Name :=
  #[`propext, `Quot.sound, `Classical.choice]

private def bannedAxiomNames : Array Name :=
  #[`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

private def bannedRefSubstrings : Array String :=
  #["_native.", "BVDecide", "panic", "dbgTrace"]

private def bannedRefExact : Array Name :=
  #[`panic, `panicCore, `panicWithPos, `panicWithPosWithDecl,
    `dbgTrace, `dbgTraceVal, `dbgTraceIfShared,
    `Option.get!, `Array.get!, `List.get!, `GetElem?.getElem!]

private def ioPrefixes : Array String :=
  #["IO", "BaseIO", "EIO", "ST", "Task"]

private def hasNamePrefix (n : Name) (prefixes : Array String) : Bool :=
  let s := n.toString
  prefixes.any fun p => s == p || s.startsWith (p ++ ".")

private def isAllowedStd (modName : Name) (allowStd : Array String) : Bool :=
  let s := modName.toString
  s == "Init" || s.startsWith "Init." ||
  allowStd.any fun p => s == p || s.startsWith (p ++ ".")

private def isCampCiteModule (modName : Name) (checkPrefixes : Array String) : Bool :=
  hasNamePrefix modName checkPrefixes

private def isBannedRef (n : Name) : Bool :=
  let s := n.toString
  bannedAxiomNames.contains n ||
  bannedRefExact.contains n ||
  bannedRefSubstrings.any (fun sub => (s.splitOn sub).length > 1) ||
  s.endsWith ".get!"

private def isIOConstant (n : Name) : Bool :=
  hasNamePrefix n ioPrefixes

private partial def collectConstRefs (e : Expr) (acc : NameSet) : NameSet :=
  match e with
  | .const c _ => acc.insert c
  | .app f a => collectConstRefs a (collectConstRefs f acc)
  | .lam _ d b _ => collectConstRefs b (collectConstRefs d acc)
  | .forallE _ d b _ => collectConstRefs b (collectConstRefs d acc)
  | .letE _ t v b _ => collectConstRefs b (collectConstRefs v (collectConstRefs t acc))
  | .mdata _ b => collectConstRefs b acc
  | .proj _ _ b => collectConstRefs b acc
  | _ => acc

private partial def collectAxiomsMemo (env : Environment) (c : Name)
    (cache : NameMap NameSet) : NameMap NameSet × NameSet :=
  match cache.find? c with
  | some axs => (cache, axs)
  | none =>
    -- Insert empty sentinel first to prevent cycles on mutual/recursive constants.
    let cache := cache.insert c {}
    match env.find? c with
    | none => (cache, {})
    | some info =>
      match info with
      | .axiomInfo _ =>
        let axs := ({} : NameSet).insert c
        (cache.insert c axs, axs)
      | _ =>
        let refs := collectConstRefs info.type {}
        let refs := match info.value? (allowOpaque := true) with
          | some v => collectConstRefs v refs
          | none => refs
        let (cache', axs) := refs.foldl (init := (cache, ({} : NameSet))) fun (cm, acc) ref =>
          let (cm', refAxs) := collectAxiomsMemo env ref cm
          let acc' := refAxs.foldl (init := acc) fun s a => s.insert a
          (cm', acc')
        (cache'.insert c axs, axs)

private def collectTransitiveImports (env : Environment) (rootMod : Name) : Array Name :=
  Id.run do
    let modNames := env.header.moduleNames
    let modData := env.header.moduleData
    let mut visited : NameSet := {}
    let mut stack : Array Name := #[rootMod]
    let mut out : Array Name := #[]
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if visited.contains cur then continue
      visited := visited.insert cur
      out := out.push cur
      match modNames.findIdx? (fun m => m == cur) with
      | none => pure ()
      | some idx =>
        if h : idx < modData.size then
          for imp in modData[idx].imports do
            if !visited.contains imp.module then
              stack := stack.push imp.module
    return out

private def splitCsv (s : String) : Array String :=
  let t := s.trimAscii.toString
  if t.isEmpty then #[]
  else (t.splitOn ",").toArray.map (fun p => p.trimAscii.toString) |>.filter (fun p => !p.isEmpty)

structure Config where
  modules : Array Name := #[]
  checkPrefixes : Array String := #["CampCite", "Tests"]
  purePrefixes : Array String := #["CampCite.Core", "CampCite.CTR13", "CampCite.APA7", "CampCite.HarvardAU", "CampCite.IEEE", "CampCite.Vancouver", "CampCite.MLA9", "CampCite.Chicago18", "CampCite.Export"]
  noLeanPrefixes : Array String := #["CampCite"]
  allowStd : Array String := #[]
  verbose : Bool := false

private def parseArgs (args : List String) : Except String Config := do
  let mut cfg : Config := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--modules" :: val :: tail =>
      cfg := { cfg with modules := (splitCsv val).map (fun s => s.toName) }
      rest := tail
    | "--check-prefixes" :: val :: tail =>
      cfg := { cfg with checkPrefixes := splitCsv val }
      rest := tail
    | "--pure-prefixes" :: val :: tail =>
      cfg := { cfg with purePrefixes := splitCsv val }
      rest := tail
    | "--no-lean-prefixes" :: val :: tail =>
      cfg := { cfg with noLeanPrefixes := splitCsv val }
      rest := tail
    | "--allow-std" :: val :: tail =>
      cfg := { cfg with allowStd := splitCsv val }
      rest := tail
    | "--verbose" :: tail =>
      cfg := { cfg with verbose := true }
      rest := tail
    | unknown :: _ =>
      throw s!"unknown flag: {unknown}"
    | [] => break
  if cfg.modules.isEmpty then
    throw "missing required --modules <Mod1,Mod2>"
  return cfg

private def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | e => e

private def isValidCtorIdxImplBody (parent : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo d =>
    match stripLams d.value with
    | .app (.app (.const `getObjTagNat _) ty) (.bvar 0) =>
      match ty.getAppFn with
      | .const fn _ => fn == parent
      | _ => false
    | _ => false
  | _ => false

private def isGeneratedCtorIdx (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "ctorIdx" =>
    match env.find? parent, Compiler.getImplementedBy? env name with
    | some (.inductInfo ind), some implName =>
      if ind.numCtors > 1 && implName == name.str "_impl" then
        match env.find? implName with
        | some implCi => isValidCtorIdxImplBody parent implCi
        | none => false
      else
        false
    | _, _ => false
  | _ => false

private def isGeneratedCtorIdxImpl (env : Environment) (name : Name) (ci : ConstantInfo) : Bool :=
  match name with
  | .str (.str parent "ctorIdx") "_impl" =>
    match env.find? parent with
    | some (.inductInfo ind) =>
      ind.numCtors > 1 &&
      Compiler.getImplementedBy? env (.str parent "ctorIdx") == some name &&
      isValidCtorIdxImplBody parent ci
    | _ => false
  | _ => false

private def checkModule (env : Environment) (cfg : Config) (modIdx : Nat) :
    IO (Array String × Nat × Nat × Array String) := do
  let modName := env.header.moduleNames[modIdx]!
  let mdata := env.header.moduleData[modIdx]!
  let mut errors : Array String := #[]
  let mut theoremCount : Nat := 0
  let mut constCount : Nat := 0
  let mut theoremSummaries : Array String := #[]

  let isPure := hasNamePrefix modName cfg.purePrefixes
  let isNoLean := hasNamePrefix modName cfg.noLeanPrefixes

  -- Check direct & transitive imports.
  if isNoLean || isPure then
    let transImps := collectTransitiveImports env modName
    for imp in transImps do
      if isNoLean && (imp == `Lean || imp.toString.startsWith "Lean.") then
        errors := errors.push s!"{modName}: forbidden transitive import of Lean module '{imp}'"
      if isPure && !hasNamePrefix imp cfg.noLeanPrefixes && !isAllowedStd imp cfg.allowStd then
        errors := errors.push s!"{modName}: pure compartment imports non-allowlisted module '{imp}'"

  -- Reject @[csimp] rules registered by this module (works with loadExts := false).
  for scopedEntry in Compiler.CSimp.ext.ext.getModuleEntries env modIdx do
    let entry := match scopedEntry with
      | .global e => e
      | .scoped _ e => e
    errors := errors.push
      s!"{modName}: forbidden @[csimp] attribute on '{entry.thmName}' ({entry.fromDeclName} -> {entry.toDeclName})"

  let mut axCache : NameMap NameSet := {}

  -- Inspect every constant emitted by this module (includes _private.* declarations).
  for ci in mdata.constants do
    let name := ci.name
    constCount := constCount + 1
    let isPrivate := name.toString.startsWith "_private."

    if ci.isUnsafe && !isGeneratedCtorIdxImpl env name ci then
      errors := errors.push s!"{modName}: unsafe declaration '{name}'"

    match ci with
    | .axiomInfo _ =>
      errors := errors.push s!"{modName}: forbidden axiom declaration '{name}'"
    | .opaqueInfo _ =>
      errors := errors.push s!"{modName}: forbidden opaque/partial/constant declaration '{name}'"
    | .thmInfo _ =>
      theoremCount := theoremCount + 1
    | .defnInfo _ =>
      if isNoncomputable env name then
        errors := errors.push s!"{modName}: noncomputable definition '{name}' in computational module"
    | _ => pure ()

    if (getExternAttrData? env name).isSome then
      errors := errors.push s!"{modName}: forbidden @[extern] attribute on '{name}'"

    if (Compiler.getImplementedBy? env name).isSome && !isGeneratedCtorIdx env name then
      errors := errors.push s!"{modName}: forbidden @[implemented_by] attribute on '{name}'"

    -- Transitive axiom allowlist.
    let (nextCache, axioms) := collectAxiomsMemo env name axCache
    axCache := nextCache
    let axList := axioms.toList.mergeSort (fun a b => a.toString < b.toString)
    for ax in axList do
      if !allowedAxioms.contains ax then
        errors := errors.push s!"{modName}: '{name}' uses forbidden axiom '{ax}'"

    match ci with
    | .thmInfo _ =>
      let ns := name.toString
      let isAutoHelper :=
        ns.endsWith ".sizeOf_spec" || ns.endsWith ".inj" || ns.endsWith ".injEq" ||
        (ns.splitOn ".eq_").length > 1 || (ns.splitOn ".match_").length > 1 ||
        (ns.splitOn "._proof_").length > 1 || (ns.splitOn ".congr_").length > 1 ||
        (ns.splitOn "._sparseCasesOn_").length > 1 || ns.endsWith ".ofNat_ctorIdx"
      if !isPrivate && !isAutoHelper then
        let axStr := if axList.isEmpty then "(none)" else String.intercalate ", " (axList.map (fun a => a.toString))
        theoremSummaries := theoremSummaries.push s!"{name} [{axStr}]"
    | _ => pure ()

    -- Direct reference checks (type + value, including theorem proof bodies).
    let refs := collectConstRefs ci.type {}
    let refs := match ci.value? (allowOpaque := true) with
      | some v => collectConstRefs v refs
      | none => refs
    for ref in refs do
      if isBannedRef ref then
        errors := errors.push s!"{modName}: '{name}' references banned constant '{ref}'"
      if isPure && isIOConstant ref then
        errors := errors.push s!"{modName}: pure declaration '{name}' references IO constant '{ref}'"

  return (errors, theoremCount, constCount, theoremSummaries)

end AuditAxioms

def main (args : List String) : IO UInt32 := do
  match AuditAxioms.parseArgs args with
  | .error msg =>
    IO.eprintln s!"AuditAxioms error: {msg}"
    return 2
  | .ok cfg =>
    initSearchPath (← findSysroot)
    let mut allErrors : Array String := #[]
    let mut totalTheorems : Nat := 0
    let mut totalConsts : Nat := 0
    let mut checkedMods : Nat := 0
    let mut allSummaries : Array String := #[]
    let mut seenMods : NameSet := {}

    -- Import each root module separately so distinct executables (e.g. CLI and Tests)
    -- may each define a top-level `main` without colliding in one Environment.
    -- Use `loadExts := false` so auditing never executes untrusted module initializers.
    for rootMod in cfg.modules do
      let env ← importModules #[{ module := rootMod : Import }] {} (trustLevel := 0) (loadExts := false)
      for idx in [:env.header.moduleNames.size] do
        let modName := env.header.moduleNames[idx]!
        if AuditAxioms.isCampCiteModule modName cfg.checkPrefixes && !seenMods.contains modName then
          seenMods := seenMods.insert modName
          checkedMods := checkedMods + 1
          let (errs, thms, consts, summaries) ← AuditAxioms.checkModule env cfg idx
          allErrors := allErrors ++ errs
          totalTheorems := totalTheorems + thms
          totalConsts := totalConsts + consts
          allSummaries := allSummaries ++ summaries

    if checkedMods == 0 then
      IO.eprintln s!"AuditAxioms error: no modules matched check prefixes {cfg.checkPrefixes.toList}"
      return 2

    if cfg.verbose then
      for s in allSummaries do
        IO.println s!"  theorem {s}"

    if allErrors.isEmpty then
      IO.println s!"AuditAxioms: PASS ({checkedMods} modules, {totalConsts} constants, {totalTheorems} theorems; axioms <= propext, Quot.sound, Classical.choice)"
      return 0
    else
      IO.eprintln s!"AuditAxioms: FAIL ({allErrors.size} issue(s) across {checkedMods} modules)"
      for err in allErrors do
        IO.eprintln s!"  - {err}"
      return 1
