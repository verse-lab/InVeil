import Veil

/- # Proof attempts against a built model (`try_proof`, `inveil.proof_attempt`)

Not part of a Lake library: `inveil.proof_attempt` compiles this file as a
cached module (`module_cache.compile_cached`), which the cached model of an
attempt imports. So it is no input of any check.

A hand-proof attempt need not elaborate the model and its clauses again: the
checker service builds them once into an `.olean`, and each attempt imports it.
`#harness_persist_module`, at the end of that model, keeps what an importing
file needs to state and prove one of its goals: Veil's module state (which Veil
keeps with `modifyState`, so no `.olean` would carry it), for `unveil_named`,
and the scope there (namespace, `open`s and options, such as the model's
`maxHeartbeats`), which `#harness_try_scope` restores in the attempt. The
attempt registers nothing with Veil's VC manager, which the import does not
carry: it is advisory, never evidence.

## What the model changed locally

A full check elaborates a proof inside the model's file, where the model's
`local` attributes and instances, its erasures (`attribute [-simp] f`) and the
`scoped` entries of the namespaces it opened are in force. No `.olean` carries
them to an importer, and Lean records no local entry, only the state it
leaves. So `#harness_persist_module` reads each simp set (every registered
simp attribute: Veil's `nextSimp`, `smtSimp`, `wpSimp`, ..., and `simp`
itself) and the instances as the model's file leaves them, and keeps what an
importer would lack: the entries in that state that are no global entry of
any module (this one's included), and what the model erased. It keeps the
namespaces whose `scoped` entries are active too. `#harness_try_scope`
activates those namespaces, then erases and adds the same entries, as local
entries again, in the attempt.

Then it compares each simp set, the instances and each simproc set with the
model's by a fingerprint taken at `#harness_persist_module`, and warns
(`notCarried`) where one differs: a simproc set the model changed locally,
which is not carried, say. `inveil.proof_attempt` passes the attributes the
model's text adds locally or erases (`attribute [local grind] f`, ...); each
that is not a simp set or `instance` is warned of too. An attempt never
differs from the full check without saying so.

## The model in two modules

`inveil.proof_attempt` may build the model in two cached modules: the model
up to its clause marker (`M0`), and the clauses with the rest of the model
(`M1`), which imports `M0` and starts with `#harness_try_scope_continue`. That
command reopens the `namespace`s and `section`s open where `M0` ended, so that
the model's own `end`s close them, and then restores the rest as
`#harness_try_scope` does. Each `#harness_persist_module` records the modules
the model is built in so far; `#harness_try_scope` opens their private
declarations under their names, as the model's own file sees them (and as
`open private … from` does): a clause, a lemma or an attempt may name a
private helper of the model. Of several imported records, the one persisted
last in the chain (`level`) is restored. -/

open Lean Elab Command Meta
open Veil

/-- A simp theorem as a simp set holds it. -/
private abbrev ThmKey := Origin × Bool × Nat

private def thmKey (t : SimpTheorem) : ThmKey := (t.origin, t.post, t.priority)

/-- An order-independent fingerprint of the elements folded in. -/
private def mix (acc : UInt64 × Nat) (tag : UInt64) (h : UInt64) : UInt64 × Nat :=
  (acc.1 + mixHash h tag, acc.2 + 1)

private def finish (acc : UInt64 × Nat) : UInt64 := mixHash acc.1 (hash acc.2)

/-- The theorems of `d` in force (not erased), by `ThmKey`. -/
private def liveKeys (d : SimpTheorems) : Std.HashSet ThmKey :=
  let add := fun (s : Std.HashSet ThmKey) (t : SimpTheorem) =>
    if d.lemmaNames.contains t.origin then s.insert (thmKey t) else s
  d.post.foldValues add (d.pre.foldValues add {})

private def simpFingerprint (d : SimpTheorems) : UInt64 := Id.run do
  let mut acc : UInt64 × Nat := (0, 0)
  for k in liveKeys d do acc := mix acc 1 (hash k)
  acc := d.toUnfold.fold (fun acc n => mix acc 2 (hash n)) acc
  acc := d.toUnfoldThms.foldl (fun acc n eqns => mix acc 3 (mixHash (hash n) (hash eqns))) acc
  acc := d.erased.fold (fun acc o => mix acc 4 (hash o)) acc
  return finish acc

private def instanceFingerprint (d : Instances) : UInt64 :=
  let acc := d.instanceNames.foldl (fun acc n e => mix acc 1 (mixHash (hash n) (hash e.priority))) (0, 0)
  finish (d.erased.fold (fun acc n => mix acc 2 (hash n)) acc)

private def simprocFingerprint (d : Simprocs) : UInt64 :=
  let acc := d.simprocNames.fold (fun acc n => mix acc 1 (hash n)) (0, 0)
  finish (d.erased.fold (fun acc n => mix acc 2 (hash n)) acc)

/-- What the model's file did to the simp set of attribute `attr` that an importer lacks. -/
structure SimpSetDelta where
  attr : Name
  erased : Array Origin
  added : Array SimpEntry
  fingerprint : UInt64
  deriving Inhabited

/-- What the model's file did to the instances that an importer lacks. -/
structure InstanceDelta where
  erased : Array Name := #[]
  added : Array InstanceEntry := #[]
  fingerprint : UInt64 := 0
  deriving Inhabited

/-- A `namespace` or `section` open at `#harness_persist_module`. -/
structure ScopeHeader where
  header : String
  currNamespace : Name
  isNoncomputable : Bool := false
  isPublic : Bool := false
  isMeta : Bool := false
  deriving Inhabited

/-- The scope at `#harness_persist_module`. -/
structure TryScope where
  opts : Options
  currNamespace : Name
  openDecls : List OpenDecl
  /-- The namespaces whose `scoped` entries are active. -/
  activeScopes : Array Name := #[]
  simpSets : Array SimpSetDelta := #[]
  instances : InstanceDelta := {}
  /-- Each simproc set's fingerprint, by its attribute. -/
  simprocs : Array (Name × UInt64) := #[]
  /-- The `namespace`s and `section`s open, outermost first (the file's own base scope left out). -/
  scopes : Array ScopeHeader := #[]
  /-- The modules the model is built in so far, whose private declarations are opened. -/
  modules : Array Name := #[]
  /-- How many modules before this one persisted the model: the record restored is the deepest. -/
  level : Nat := 0
  deriving Inhabited

private initialize tryScopeExt : SimplePersistentEnvExtension TryScope (Option TryScope) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ e => some e
    addImportedFn := fun es => es.foldl (fun s arr => arr.foldl (fun s e =>
      match s with
      | some p => if e.level ≥ p.level then some e else s
      | none => some e) s) none }

/-- The global entries of `ext`, of every imported module and of this file: what an importer has. -/
private def globalEntries [Inhabited σ] (env : Environment) (ext : ScopedEnvExtension α β σ) : Array α := Id.run do
  let mut found := #[]
  for i in [0:env.allImportedModuleNames.size] do
    for e in ext.ext.getModuleEntries env i do
      if let .global a := e then found := found.push a
  for e in (ext.ext.getState env).newEntries.reverse do
    if let .global a := e then found := found.push a
  return found

private def simpDelta (env : Environment) (attr : Name) (ext : SimpExtension) : SimpSetDelta := Id.run do
  let top := ext.getState env
  let mut thms : Std.HashSet ThmKey := {}
  let mut unfold : NameSet := {}
  let mut unfoldThms : NameSet := {}
  for e in globalEntries env ext do
    match e with
    | .thm t => thms := thms.insert (thmKey t)
    | .toUnfold n => unfold := unfold.insert n
    | .toUnfoldThms n _ => unfoldThms := unfoldThms.insert n
  -- An entry the model erased and then added again is added again after the erasure.
  let again := fun (o : Origin) => top.erased.contains o
  let mut added : Array SimpEntry := #[]
  let mut seen : Std.HashSet ThmKey := {}
  for t in top.pre.values ++ top.post.values do
    let k := thmKey t
    if top.lemmaNames.contains t.origin && (!thms.contains k || again t.origin) && !seen.contains k then
      seen := seen.insert k
      added := added.push (.thm t)
  added := top.toUnfold.fold (init := added) fun added n =>
    if !unfold.contains n || again (.decl n) then added.push (.toUnfold n) else added
  added := top.toUnfoldThms.foldl (init := added) fun added n eqns =>
    if !unfoldThms.contains n then added.push (.toUnfoldThms n eqns) else added
  return { attr, erased := top.erased.toList.toArray, added, fingerprint := simpFingerprint top }

private def instanceDelta (env : Environment) : InstanceDelta := Id.run do
  let top := instanceExtension.getState env
  let mut global : Std.HashSet (Name × Nat) := {}
  for e in globalEntries env instanceExtension do
    if let some n := e.globalName? then global := global.insert (n, e.priority)
  let added := top.instanceNames.foldl (init := #[]) fun added n e =>
    if global.contains (n, e.priority) then added else added.push e
  return { erased := top.erased.toList.toArray, added, fingerprint := instanceFingerprint top }

/-- The namespaces whose `scoped` entries are active, in any scoped extension. -/
private def activeScopes (env : Environment) : IO (Array Name) := do
  let mut found : NameSet := {}
  for ext in (← scopedEnvExtensionsRef.get) do
    if let top :: _ := (ext.ext.getState env).stateStack then
      found := top.activeScopes.foldl (·.insert ·) found
  return found.toArray.qsort Name.quickLt

syntax (name := harnessPersistModule) "#harness_persist_module" (ppSpace str)* : command

@[command_elab harnessPersistModule]
def elabHarnessPersistModule : CommandElab := fun stx => do
  let mod ← getCurrentModule (errMsg := m!"#harness_persist_module runs inside a Veil module")
  if mod._vcGenerationDeferred then
    logInfo "inveil: cached model has deferred verification"
  -- As global entries, the states reach every file that imports this one.
  localEnv.add (localEnv.getState (← getEnv))
  globalEnv.add (globalEnv.getState (← getEnv))
  let scope ← getScope
  let env ← getEnv
  let simpSets := (← simpExtensionMapRef.get).toArray.qsort (fun a b => a.1.quickLt b.1)
    |>.map fun (attr, ext) => simpDelta env attr ext
  -- Python reads this from the cached M0 build before deciding whether to elaborate M1.
  let attrs := stx[1].getArgs.filterMap (·.isStrLit?)
  if !attrs.isEmpty && attrs.all (fun a => a == "instance" || simpSets.any (·.attr == a.toName)) then
    logInfo "inveil: prefix attributes can be restored"
  let simprocs := (← Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => a.1.quickLt b.1)
    |>.map fun (attr, ext) => (attr, simprocFingerprint (ext.getState env))
  let active ← activeScopes env
  let before := tryScopeExt.getState env
  let scopes := ((← getScopes).reverse.drop 1).toArray.map fun (s : Scope) =>
    { header := s.header, currNamespace := s.currNamespace, isNoncomputable := s.isNoncomputable,
      isPublic := s.isPublic, isMeta := s.isMeta : ScopeHeader }
  let modules := (before.map (·.modules)).getD #[] |>.push (← getMainModule)
  modifyEnv (tryScopeExt.addEntry · { opts := scope.opts, currNamespace := scope.currNamespace,
                                      openDecls := scope.openDecls, activeScopes := active,
                                      simpSets, instances := instanceDelta env, simprocs, scopes, modules,
                                      level := (before.map (·.level + 1)).getD 0 })

/-- The start of a warning that the attempt's environment differs from the model's. -/
def notCarried : String := "not carried into this attempt:"

private def applySimpDelta (d : SimpSetDelta) : CommandElabM Unit := do
  let some ext ← liftCoreM (getSimpExtension? d.attr)
    | logWarning m!"{notCarried} the simp set `{d.attr}`, unknown here"
  modifyEnv fun env => ext.modifyState env fun s => d.erased.foldl SimpTheorems.eraseCore s
  let cur := ext.getState (← getEnv)
  let live := liveKeys cur
  for e in d.added do
    let present := match e with
      | .thm t => live.contains (thmKey t)
      | .toUnfold n => cur.toUnfold.contains n
      | .toUnfoldThms n eqns => cur.toUnfoldThms.find? n == some eqns
    unless present do modifyEnv (ext.addLocalEntry · e)
  unless simpFingerprint (ext.getState (← getEnv)) == d.fingerprint do
    logWarning m!"{notCarried} the simp set `{d.attr}` differs from the model's"

private def applyInstanceDelta (d : InstanceDelta) : CommandElabM Unit := do
  modifyEnv fun env => instanceExtension.modifyState env fun s => d.erased.foldl Instances.eraseCore s
  let cur := instanceExtension.getState (← getEnv)
  for e in d.added do
    let present := e.globalName?.any fun n => (cur.instanceNames.find? n).any (·.priority == e.priority)
    unless present do modifyEnv (instanceExtension.addLocalEntry · e)
  unless instanceFingerprint (instanceExtension.getState (← getEnv)) == d.fingerprint do
    logWarning m!"{notCarried} the instances differ from the model's"

/-- The private declarations of `saved`'s modules, each under its name and, inside the current
namespace, its name relative to it (as `open private … from` opens them). -/
private def openPrivates (saved : TryScope) : CommandElabM Unit := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let mut decls : List OpenDecl := []
  for mod in saved.modules do
    let some idx := env.getModuleIdx? mod | continue
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some u := privateToUserName? n | continue
      if u.isInternalDetail then continue
      decls := .explicit u n :: decls
      if ns != .anonymous && ns.isPrefixOf u && ns != u then
        decls := .explicit (u.replacePrefix ns .anonymous) n :: decls
  modifyScope fun s => { s with openDecls := decls ++ s.openDecls }

/-- Restore `saved` in the current scope; `attrs`: the model's local or erased attributes. -/
private def restoreTryScope (saved : TryScope) (attrs : Array String) : CommandElabM Unit := do
  modifyScope fun scope => { scope with opts := saved.opts, currNamespace := saved.currNamespace,
                                        openDecls := saved.openDecls }
  openPrivates saved
  for ns in saved.activeScopes do
    activateScoped ns
  for d in saved.simpSets do
    applySimpDelta d
  applyInstanceDelta saved.instances
  let env ← getEnv
  let simprocSets ← Simp.simprocExtensionMapRef.get
  for (attr, fingerprint) in saved.simprocs do
    if let some ext := simprocSets[attr]? then
      unless simprocFingerprint (ext.getState env) == fingerprint do
        logWarning m!"{notCarried} the simproc set `{attr}` differs from the model's"
    else
      logWarning m!"{notCarried} the simproc set `{attr}`, unknown here"
  let simpAttrs ← simpExtensionMapRef.get
  for name in attrs do
    unless name == "instance" || simpAttrs.contains name.toName do
      logWarning m!"{notCarried} the model's file-local declaration or attribute `{name}`"

private def savedTryScope (cmd : String) : CommandElabM TryScope := do
  let some saved := tryScopeExt.getState (← getEnv)
    | throwError "{cmd}: no imported model ran #harness_persist_module"
  return saved

/-- `#harness_try_scope "a" "b"`: restore the model's scope and what it
changed locally. `a`, `b`: the attributes the model's text adds locally or
erases (`inveil.proof_attempt`), each warned of unless it is carried. -/
syntax (name := harnessTryScope) "#harness_try_scope" (ppSpace str)* : command

@[command_elab harnessTryScope]
def elabHarnessTryScope : CommandElab := fun stx => do
  restoreTryScope (← savedTryScope "#harness_try_scope") (stx[1].getArgs.filterMap (·.isStrLit?))

/-- `#harness_try_scope_continue "a" "b"`: the model goes on in this file
(`M1`): reopen the `namespace`s and `section`s open where the imported part
ended, then restore the rest as `#harness_try_scope` does. -/
syntax (name := harnessTryScopeContinue) "#harness_try_scope_continue" (ppSpace str)* : command

@[command_elab harnessTryScopeContinue]
def elabHarnessTryScopeContinue : CommandElab := fun stx => do
  let saved ← savedTryScope "#harness_try_scope_continue"
  for h in saved.scopes do
    modify fun s => { s with scopes := { s.scopes.head! with
      header := h.header, currNamespace := h.currNamespace, isNoncomputable := h.isNoncomputable,
      isPublic := h.isPublic, isMeta := h.isMeta } :: s.scopes }
    pushScope
  restoreTryScope saved (stx[1].getArgs.filterMap (·.isStrLit?))

/-- Refuse a temporal proof attempt when the model relies on trusted invariants.
The accepted theorem must be paired with ordinary, inductively checked clauses. -/
syntax (name := harnessRequireTemporalInductive) "#harness_require_temporal_inductive" : command

@[command_elab harnessRequireTemporalInductive]
def elabHarnessRequireTemporalInductive : CommandElab := fun _ => do
  let mod ← getCurrentModule
  unless mod.trustedInvariants.isEmpty do
    throwError "temporal proofs require inductive clauses; replace trusted invariants with ordinary invariants"

/-! ## The heartbeat budget of a temporal, refinement or theorem-goal body

A Veil module sets `maxHeartbeats` for each of its declarations, and the whole body of a
`prove_temporal_by` declaration, every `thave` in it included, shares that one budget: the count
starts with the command. `inveil_heartbeats_at_least N in` raises the budget of the command it
wraps to at least `N` (no limit, `0`, stays none); a body's own opening
`set_option maxHeartbeats N in` lines wrap the declaration inside it, and so decide.

When the budget runs out, Lean reports the timeout where the exhausted `whnf` ran, which can be the
declaration itself rather than a line of the body. `inveil_measured` runs a body's top-level steps
one by one and reports, at each step, the heartbeats it used (in `maxHeartbeats` units) and whether
the budget ran out in it: `inveil_step <heartbeats> <ok|ran_out|failed>`. A `set_option … in` step
is entered, as Lean's own tactic does, so that its steps are measured one by one. -/

namespace InVeil.Heartbeats

open Lean Elab Command Tactic

syntax (name := atLeast) "inveil_heartbeats_at_least " num " in " command : command

@[command_elab atLeast] def elabAtLeast : CommandElab := fun stx => do
  let some floor := stx[1].isNatLit? | throwUnsupportedSyntax
  let current := maxHeartbeats.get (← getOptions)
  let budget := if current == 0 then 0 else max current floor
  withScope (fun scope => { scope with opts := maxHeartbeats.set scope.opts budget }) do
    elabCommand stx[3]

syntax (name := measured) "inveil_measured" tacticSeq : tactic

/-- The steps of a tactic sequence, indented or bracketed. -/
private def steps (seq : Syntax) : Array Syntax :=
  let inner := seq[0]
  if inner.getKind == ``Parser.Tactic.tacticSeq1Indented then inner[0].getSepArgs else inner[1].getSepArgs

private def report (step : Syntax) (before : Nat) (status : String) : TacticM Unit := do
  let used := ((← IO.getNumHeartbeats) - before) / 1000
  logInfoAt step m!"inveil_step {used} {status}"

partial def run (seq : Syntax) : TacticM Unit := do
  for step in steps seq do
    if step.getKind == ``Parser.Tactic.set_option then
      let (options, _) ← Elab.elabSetOption step[1] step[3]
      withOptions (fun _ => options) (run step[5])
      continue
    let before ← IO.getNumHeartbeats
    tryCatchRuntimeEx (evalTactic step) fun ex => do
      unless ex.isInterrupt do
        report step before (if ex.isMaxHeartbeat then "ran_out" else "failed")
      throw ex
    report step before "ok"

@[tactic measured] def evalMeasured : Tactic := fun stx => run stx[1]

end InVeil.Heartbeats
