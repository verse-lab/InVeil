import VeilRefinement.Registry
import VeilRefinement.FiniteFields
import VeilRefinement.AssumptionWitness
import VeilRefinement.Simulate
import VeilRefinement.Native
import VeilRefinement.StateMap
import VeilRefinement.PortMap
import VeilRefinement.Replay
import VeilRefinement.Relational

namespace Veil.ModelChecker.Refinement
open Lean Elab Command Parser.Term Veil.ModelChecker.Concrete
open Lean.Parser.Tactic (optConfig)

private initialize theoremGoals : TagDeclarationExtension ← mkTagDeclarationExtension

private def theoremObligation [Monad m] [MonadEnv m] [MonadError m] (owner name : Name) : m Ident := do
  let decl := owner ++ name ++ `ProofObligation
  unless theoremGoals.isTagged (← getEnv) decl do
    throwError "{owner} has no theorem_goal named {name}"
  return mkIdent (`_root_ ++ decl)

/-- A proposition over the module theory. Declare it after `#gen_spec` so
the proof obligation uses the complete collection of module assumptions. -/
syntax "theorem_goal " "[" ident "]" term : command

elab_rules : command
  | `(theorem_goal [$name:ident] $formula:term) => do
    let mod ← (← getCurrentModule).ensureVerificationSpec name
    let dk := mod._derivedDefinitions[assembledAssumptionsName]!.declarationKind
    let ((params, _), _) ← mod.declarationSplitBindersArgs assembledAssumptionsName dk
    let binders ← params.mapM mkImplicitBinder
    let th := mkVeilImplementationDetailIdent `th
    let body ← liftTermElabM <| mod.withTheoryAndStateTermTemplate
      [(.theory, th, true)] (some (← `(Prop))) (fun _ _ => pure formula)
    let pred := mkIdentFrom name (name.getId ++ `Predicate)
    let obligation := mkIdentFrom name (name.getId ++ `ProofObligation)
    elabCommand (← `(noncomputable def $pred $[$binders]* ($th : $environmentTheory) : Prop := $body))
    let (base, extra, _) ← mod.declarationSplitParams assembledAssumptionsName dk
    let concrete ← mod.theoryStx
    let mut fixedBinders := #[]
    let mut fixedArgs := #[]
    for p in base do
      match p.kind with
      | .backgroundTheory => fixedArgs := fixedArgs.push concrete
      | .moduleTypeclass .backgroundTheory => fixedArgs := fixedArgs.push (← `(inferInstance))
      | _ =>
        fixedBinders := fixedBinders.push (← p.binder)
        fixedArgs := fixedArgs.push (← p.arg)
    for _ in extra do fixedArgs := fixedArgs.push (← `(inferInstance))
    elabCommand (← `(noncomputable def $obligation : Prop := by
      classical
      exact ∀ $[$fixedBinders]* ($th : $concrete),
        @$assembledAssumptions $fixedArgs* $th → @$pred $fixedArgs* $th))
    modifyEnv fun env => theoremGoals.tag env (mod.name ++ obligation.getId)

/-- Resolve the same registered obligation for a refutation outside the model namespace. -/
elab "theorem_goal_type " owner:ident goal:ident : term => do
  Term.elabTerm (← theoremObligation owner.getId goal.getId) (some (mkSort .zero))

/-- Prove the statement recorded by the model in the current Veil module. -/
syntax "prove_theorem_goal_by " "[" ident "]" Lean.Parser.Tactic.tacticSeq : command
elab_rules : command
  | `(prove_theorem_goal_by [$name:ident] $proof:tacticSeq) => do
    let target ← theoremObligation (← getCurrentModule).name name.getId
    elabCommand (← `(theorem $(mkIdent (name.getId ++ `checked)) : $target := by $proof))

syntax "#check_theorem_goal " ident : command
elab_rules : command
  | `(#check_theorem_goal $name:ident) => do
    let target ← theoremObligation (← getCurrentModule).name name.getId
    elabCommand (← `(#print $target))

/-- Run one refinement check: the shared obligations, then the configured search,
driven as `exec` says (by default: on its own progress instance, never cancelled). -/
@[noinline, nospecialize]
def run {ρ σ κ η α κa : Type} {T : Type → Type} [Hashable σ] [Display ρ] [Display σ] [Display κ]
    [Display η] [Display α] [Display κa] [LabelTable κ T]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool) (key : α → UInt64)
    (cfg : Config) (exec : Execution := {})
    (diagnose : Option (Json → ViolationKind → Trace ρ σ κ → TracePicks → Json) := none)
    (ambiguous : σ → Bool := fun _ => false) : IO Json := do
  -- A windowed model runs inside its window, whatever runs on it.
  if let some bounds := c.window then
    Window.useBounds bounds
    Window.resetUsage
    -- Its assumptions, once, over the window: an instance outside them shows nothing.
    let failed ← windowedAssumptionsFailing c
    unless failed.isEmpty do
      return Json.mkObj [("error", toJson s!"the instance violates the model's assumption(s) {failed}, \
          evaluated over the window"), ("violated_assumptions", toJson failed),
        ("windowed", ← windowedJson c (cfg.mode == .bfs) false)]
    -- Its havocs of functions, from their counts alone, before any is built.
    let over := windowHavocsTooLarge c bounds.havocCap
    unless over.isEmpty do
      return (windowHavocError over bounds.havocCap).setObjVal! "windowed" (← windowedJson c (cfg.mode == .bfs) false)
  if let some (abstractTrace, deadline) := exec.realise then
    return ← Replay.realise c a project equal abstractTrace deadline
  if let some recorded := exec.replay then
    if let some msg := configError cfg c.names a.names then
      return Json.mkObj [("kind", "refinement_replay"), ("error", toJson msg)]
    return Replay.refinement c a project equal cfg recorded
  let details : ProgressDetails := match cfg.mode with
    | .bfs => .modelCheck {}
    | .simulate => .simulation {}
  let (instanceId, cancelToken) ← match exec.progress with
    | some (id, token) => do
      -- The caller's instance, made one of this mode's.
      if let some refs ← getProgressRefs id then refs.progressRef.modify ({ · with details })
      pure (id, token)
    | none => allocProgressInstance details
  let checked ← if exec.skipPreflight then pure (.ok (.null, .null)) else
    preflight c a project equal key cfg instanceId cancelToken exec.deadline exec.phaseFile
  let json ← match checked with
    | .error json => pure (json.setObjVal! "search_scope"
        (searchScope c cfg (if cfg.maxDepth == 0 then [] else [cfg.maxDepth])))
    | .ok (initial, paths) => do
      unless exec.preflightOnly || (← cancelToken.isSet) do
        writePhase exec.phaseFile (if cfg.mode == .bfs then "breadth-first search" else "random walks")
      let json ← if exec.preflightOnly then pure (Json.mkObj [("result", "preflight_ok")]) else match cfg.mode with
        | .bfs => bfs c a project equal cfg instanceId cancelToken exec.pollMs exec.deadline (if exec.native then exec.workers else 1) diagnose
        | .simulate =>
          simulate c a project equal cfg instanceId cancelToken exec.deadline exec.seed exec.workers exec.workerIndex
            exec.walkLimitFile exec.captureWalks exec.seenFile exec.coverageStallMs exec.coverageFile exec.stopFile
            (diagnose := diagnose) (ambiguous := ambiguous)
      let json := json.setObjVal! "observation_paths_checked" (toJson (cfg.observationPaths.map (·.name)))
      let json := if paths.isNull then json else json.setObjVal! "observation_path_steps" paths
      pure (if initial.isNull then json else json.setObjVal! "initial_state_obligation" initial)
  let json := json.setObjVal! "mode" (if cfg.mode == .bfs then "bfs" else "simulate")
  let exhaustive := (json.getObjValD "termination_reason").getObjValD "kind" == "explored_all_reachable_states"
  let report ← windowedJson c (cfg.mode == .bfs) exhaustive
  let json := if report.isNull then json else json.setObjVal! "windowed" report
  -- A function enumeration too large to build built none: what the check
  -- found is missing its candidates (a havoc instance elaboration did not see).
  let oversized ← Window.oversized.get
  let json := if c.window.isNone || oversized.isEmpty then json else
    Json.mkObj [
      ("error", toJson s!"window_havoc_too_large: an enumeration of a function type over the window would have \
        built {oversized.toList} functions, more than the cap; it built none, so the check took none of them \
        and its result is void. Give that pick candidate functions in the executable setup \
        (`MultiExtractor.PartialCandidates`), or raise `Window.Config`'s `havocCap`."),
      ("error_kind", "window_havoc_too_large"), ("havoc_cap", toJson (c.window.map (·.havocCap) |>.getD 0)),
      ("oversized_enumerations", toJson oversized), ("void_result", json)]
  finishProgress instanceId json
  return json

/-- Relational checks use the same search drivers and native entry point. -/
def runRelation {ρ σ κ η α κa : Type} {T : Type → Type}
    [Hashable σ] [Display ρ] [Display σ] [Display κ] [Display η] [Display α] [Display κa]
    [Inhabited α] [LabelTable κ T]
    (c : Model ρ σ κ) (a : Model η α κa) (r : Relational.Relation σ α)
    (equal : α → α → Bool) (key : α → UInt64) (cfg : Config) (exec : Execution := {}) : IO Json := do
  if let some (input, deadline) := exec.realise then
    return ← Replay.realise c a (fun _ => default) equal input deadline (related := r.holds)
  if let some msg := configError cfg c.names a.names then return Json.mkObj [("error", toJson msg)]
  if let some input := exec.replay then
    return Relational.replay c a r equal cfg input
  let details : ProgressDetails := if cfg.mode == .bfs then .modelCheck {} else .simulation {}
  let (instanceId, cancel) ← match exec.progress with
    | some p => pure p
    | none => allocProgressInstance details
  let exec := { exec with progress := some (instanceId, cancel) }
  let checked ← Relational.preflight c a r equal instanceId cancel exec
  let (states, initialReport) ← match checked with
    | .ok result => pure result
    | .error result =>
      let result := (result.setObjVal! "mode" (if cfg.mode == .bfs then "bfs" else "simulate")).setObjVal!
        "search_scope" (searchScope c cfg (if cfg.maxDepth == 0 then [] else [cfg.maxDepth]))
      finishProgress instanceId result
      return result
  let mut paths := #[]
  for path in (if exec.skipPreflight then [] else cfg.observationPaths) do
    match Relational.checkPath c a r equal cfg path with
    | .ok classes => paths := paths.push (pathClassesJson path.name classes)
    | .error (failure, inconclusive) =>
      let result := Json.mkObj ([("result",
        Json.str (if inconclusive then "inconclusive_relation" else "observation_path_failed"))] ++ failure.json path)
      finishProgress instanceId result
      return result
  let cc := Relational.mark (Relational.concrete c a r equal cfg states)
  let aa := Relational.abstractModel a
  let result ← run cc aa (·.carried) (Relational.optionEqual equal) (fun s => s.map key |>.getD 0)
    { cfg with observationPaths := [] } { exec with skipPreflight := true }
    (diagnose := some (fun fp kind t picks => Relational.diagnose c a r equal cfg fp kind (Relational.unmark t) picks))
    (ambiguous := (·.ambiguous))
  let result := if cfg.mode == .bfs then
    let stats := (result.getObjValAs? (Array Json) "action_statistics").toOption.getD #[]
    let count := stats.foldl (fun count row =>
      if (row.getObjValD "label").getObjValD "relation_ambiguous" == .bool true then
        count + (row.getObjValAs? Nat "statesGenerated").toOption.getD 0 else count) 0
    result.setObjVal! "ambiguous_steps" (toJson count)
    else result
  let result := (result.setObjVal! "observation_paths_checked" (toJson (cfg.observationPaths.map (·.name)))).setObjVal!
    "initial_state_obligation" initialReport
  let result := if exec.skipPreflight then result else result.setObjVal! "observation_path_steps" (Json.arr paths)
  finishProgress instanceId result
  return result

/-- Assign a whole function field using its generated representation dictionary. -/
def writeField {dom : List Type} {cod rep : Type}
    [Inhabited rep] (inst : FieldRepresentation dom cod rep)
    (f : CanonicalField dom cod) : rep :=
  inst.setSingle (IteratedProd.default (@Option.none)) f default

/-- Build the current module's executable model by Veil's partial extraction (`#extract` without
`!`, otherwise the command `#gen_executable` runs): a pick takes its candidates from a
`MultiExtractor.PartialCandidates` instance, each proved to satisfy the pick's predicate, where no
complete list (`MultiExtractor.Candidates`) is found. Every transition of the result is one of the
model; not every one need be there. The checker's driver runs it after an executable setup; later
executable checks (such as `#model_check`) find the model built. -/
syntax "#refinement_partial_executable" : command

/-- The structures without parameters in `ty` and in their fields' types,
innermost first: what a windowed check enumerates through their components. -/
partial def windowedStructures (ty : Expr) : MetaM (Array Name) := do
  let rec go (ty : Expr) (out : Array Name) : MetaM (Array Name) := do
    let ty ← Meta.whnfR ty
    let mut out := out
    for a in ty.getAppArgs do out ← go a out
    let some c := ty.getAppFn.constName? | return out
    if out.contains c || !isStructure (← getEnv) c || ty.getAppNumArgs != 0 then return out
    for field in getStructureFields (← getEnv) c do
      if let some proj := getProjFnForField? (← getEnv) c field then
        if let some info := (← getEnv).find? proj then
          out ← Meta.forallTelescope info.type fun _ body => go body out
    return out.push c
  go ty #[]

/-- Declare, in a windowed check's file, the enumeration of structure `c`
through its components' windowed ones: every value whose fields are values of
their types' enumerations. A function of `Window.Read` that is never
extracted, as the prelude's (`simulation.WINDOW_PRELUDE`), so that each use
reads the current window: a derived instance would be a compiled constant,
holding the window current when it was first evaluated. A structure with a
field whose type depends on another is derived as Veil derives it. -/
def windowStructureEnumeration (c : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless isStructure env c do return
  let ctor := getStructureCtor env c
  let types? ← liftTermElabM <| Meta.forallTelescope ctor.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let t ← Meta.inferType x
      if t.hasFVar then return none
      out := out.push (← PrettyPrinter.delab t)
    return some out
  let some types := types? | do
    elabCommand (← `(deriving instance $(mkIdent ``Veil.Enumeration):ident for $(mkIdent (`_root_ ++ c)):ident))
  let names := (List.range types.size).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
  let mut body ← `([$(mkIdent (`_root_ ++ ctor.name)) $names*])
  for (t, x) in (types.zip names).reverse do
    body ← `((Veil.Enumeration.allValues (α := $t)).flatMap fun $x => $body)
  elabCommand (← `(@[never_extract] instance (priority := high) [Veil.ModelChecker.Refinement.Window.Read] :
      Veil.Enumeration $(mkIdent (`_root_ ++ c)) where
    allValues := $body
    complete a := $(mkIdent Window.preludeAxiom) _ a))

/-- The string of a pick's name, `some "f"`. -/
def pickName? (e : Expr) : Option String :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Option.some _, #[_, .lit (.strVal s)] => some s
  | _, _ => none

/-- The havocs of functions (`f X := *`: a `MonadNonDet.pick` of a function
type) in `mod`'s initializer and actions, each with its type instantiated
with the instance's sorts (`params`, as `sorts`); none whose type mentions
anything else. -/
def windowHavocPicks (mod : Veil.Module) (params : Array Name) (sorts : Array Expr) :
    MetaM (Array (Name × String × Expr)) := do
  let mut out := #[]
  for act in #[`initializer] ++ mod.actions.map (·.name) do
    let some info := (← getEnv).find? (mod.name ++ act) | continue
    let some value := info.value? | continue
    let found ← Meta.lambdaTelescope value fun xs body => do
      let mut subst : Array (Expr × Expr) := #[]
      for x in xs do
        let n ← x.fvarId!.getUserName
        if let some i := params.idxOf? n then
          if h : i < sorts.size then subst := subst.push (x, sorts[i])
      let picks : IO.Ref (Array (String × Expr)) ← IO.mkRef #[]
      Meta.forEachExpr body fun e => do
        if e.isAppOf ``MonadNonDet.pick && e.getAppNumArgs ≥ 4 then
          let args := e.getAppArgs
          let ty := args[2]!
          if ty.isForall then
            let ty := ty.replaceFVars (subst.map (·.1)) (subst.map (·.2))
            unless ty.hasFVar || ty.hasLooseBVars do
              picks.modify (·.push ((pickName? args[3]!).getD "?", ty))
      picks.get
    for (n, ty) in found do out := out.push (act, n, ty)
  return out

/-- The `HavocPick`s of a windowed model's instance (`Model.windowHavocs`),
each with its count as a compiled function of `()` declared under `ns`: its
candidates from the executable setup, when it gives a
`MultiExtractor.PartialCandidates` for it, or the functions over the window
(`Window.Card`). With the windowed enumerations active. -/
def windowHavocTerms (mod : Veil.Module) (ns : Name) (params : Array Name) (args : Array Term) :
    CommandElabM (Array Term) := do
  let found ← liftTermElabM do
    let sorts ← args.mapM fun a => do instantiateMVars (← Term.elabTerm a none)
    let picks ← windowHavocPicks mod params sorts
    let mut out : Array (Name × String × String × Name × Bool) := #[]
    for (act, target, ty) in picks do
      let pred := Expr.lam `_ ty (mkConst ``True) .default
      let candidates := mkApp2 (mkConst ``MultiExtractor.PartialCandidates [levelZero]) ty pred
      let some partialInst ← Meta.synthInstance? candidates | continue
      let supplied := !partialInst.isAppOf ``MultiExtractor.PartialCandidates.of_Candidates
      let count ← if supplied then
          let found := mkApp4 (mkConst ``MultiExtractor.PartialCandidates.find [levelZero]) ty pred partialInst
            (mkConst ``Unit.unit)
          let len ← Meta.mkAppM ``List.length #[found]
          pure (Expr.lam `_ (mkConst ``Unit) len .default)
        else
          let some cardInst ← Meta.synthInstance? (mkApp (mkConst ``Window.Card) ty) | continue
          pure (Expr.lam `u (mkConst ``Unit) (mkApp3 (mkConst ``Window.Card.card) ty cardInst (.bvar 0)) .default)
      let name := ns ++ Name.mkSimple s!"havocCount{out.size}"
      let declTy ← mkArrow (mkConst ``Unit) (mkConst ``Nat)
      addAndCompile (.defnDecl (mkDefinitionValEx name [] declTy count .opaque .safe [name]))
      let tyText := toString (← Meta.ppExpr ty)
      out := out.push (act, target, tyText, name, supplied)
    return out
  found.mapM fun (act, target, ty, name, supplied) =>
    `(HavocPick.mk $(quote act) $(quote target) $(quote ty) $(mkIdent (`_root_ ++ name)) $(quote supplied))

/-- Make the windowed enumerations active (`VeilRefinement.Window`): the scoped
instances an explicit check's generated source declares in `InVeilWindowed`,
with their axiom (`simulation.WINDOW_PRELUDE`). Nothing else declares them: a
windowed model runs only in an explicit check. -/
def requireWindowPrelude (mod : Name) : CommandElabM Unit := do
  unless (← getEnv).contains Window.preludeAxiom do
    throwError "{mod} has a field over a type with no finite enumeration (such as Int or Nat): it runs only \
      windowed, in an explicit refinement check, whose generated source declares the windowed enumerations \
      (`VeilRefinement.Window`); this source does not"
  activateScoped Window.preludeNamespace

/-- Veil's partial extraction of `mod` (`#refinement_partial_executable`). With
`windows`, the windowed enumerations (`VeilRefinement.Window`) are in scope. -/
def extractPartial (mod : Veil.Module) (windows : Bool) : CommandElabM Unit := do
  -- As `Veil.Extract.bindersToInjectForExecution` (private there).
  let repConfigs ← resolveConcreteRepConfigs mod._concreteRepConfig
  let binders ← mod.assumeInstArgsWithConcreteRepConfig mod.mutableComponents repConfigs
    ConcreteRepConfig.domainLawfulFieldRepInstances ConcreteRepConfig.codomainLawfulFieldRepInstances
    #[``Repr, ``Display, ``Enumeration] #[``Inhabited, ``DecidableEq] false
  let binders := binders.push (← `(bracketedBinder| [$(mkCIdent ``LogSwitch)]))
  let cfgStx ← `(Lean.Parser.Tactic.optConfig| ($(mkIdent `borrowArgs):ident := $(mkIdent ``true)))
  let extract ← `(command|
    attribute [local dsimpFieldRepresentationGet, local dsimpFieldRepresentationSet] $instEnumerationForIteratedProd in
    #extract $cfgStx log_entry_being $(mkIdent ``Veil.Choice)
    injection_begin
      $[$binders]*
    injection_end)
  if windows then requireWindowPrelude mod.name
  elabVeilCommand extract
  for cmd in ← Extract.Module.assembleEnumerableTransitionSystem mod do
    elabVeilCommand cmd

/-- Run `k`; keep what it did when it logged no error and left `mod`'s
executable model free of `sorry`, and otherwise undo it, its messages
included. Whether it succeeded. -/
def attemptExtraction (mod : Veil.Module) (k : CommandElabM Unit) : CommandElabM Bool := do
  let saved ← get
  modify fun st => { st with messages := {} }
  let ok ← try
      k
      let env ← getEnv
      let clean := match env.find? (mod.name ++ `enumerableTransitionSystem) with
        | some info => !(info.value?.any (·.hasSorry))
        | none => false
      pure (clean && !(← get).messages.hasErrors)
    catch _ => pure false
  if ok then modify fun st => { st with messages := saved.messages ++ st.messages }
  else set saved
  return ok

/-- Whether `cmd` elaborates without an error; nothing it did is kept. -/
def elaboratesCleanly (cmd : TSyntax `command) : CommandElabM Bool := do
  let saved ← get
  modify fun st => { st with messages := {} }
  let ok ← try elabCommand cmd; pure !(← get).messages.hasErrors catch _ => pure false
  set saved
  return ok

namespace FiniteTheorem

/-- Enumerate finite truth tables when the statement quantifies over ternary
relations. Classical reasoning identifies predicates with their truth tables
only in the equivalence proof; the decision procedure enumerates Booleans. -/
scoped instance {A B C : Type} (p : (A → B → C → Prop) → Prop)
    [Decidable (∀ f : A → B → C → Bool, p (fun a b c => f a b c = true))] :
    Decidable (∀ r, p r) :=
  decidable_of_iff (∀ f : A → B → C → Bool, p (fun a b c => f a b c = true)) (by
    classical
    constructor
    · intro h r
      have eq : (fun a b c => decide (r a b c) = true) = r := by
        funext a b c
        simp
      simpa only [eq] using h (fun a b c => decide (r a b c))
    · intro h f
      exact h _)

end FiniteTheorem

/-- Evaluate the declared predicate on the profile's sorts and immutable fields.
A split execution model can have additional fields in its finite theory. -/
syntax "#eval_theorem_goal " ident ident term:max term:max : command

elab_rules : command
  | `(#eval_theorem_goal $owner:ident $goal:ident $sorts:term $thy:term) => do
    let mod ← getCurrentModule
    let symbolic := (findExportedModule? (← getEnv) owner.getId).getD mod
    let instTy := mkIdent (mod.name ++ `Instantiation)
    let sortsTerm ← `(($sorts : $instTy))
    let sortArgs ← (← mod.uninterpretedParamIdents).mapM fun id => `($sortsTerm.$id)
    let finiteTy := mkIdent (mod.name ++ `Theory)
    let finiteTh ← `(($thy : $finiteTy $sortArgs*))
    let fields ← symbolic.immutableComponents.mapM fun sc => do
      let field := mkIdent sc.name
      `(structInstField| $field:ident := $finiteTh.$field)
    let ownerTy := mkIdent (owner.getId ++ `Theory)
    let ownerArgs ← (← symbolic.uninterpretedParamIdents).mapM fun id => `($sortsTerm.$id)
    let th ← `(({ $fields:structInstField,* } : $ownerTy $ownerArgs*))
    let pred := mkIdent (owner.getId ++ goal.getId ++ `Predicate)
    let spec ← theoremObligation owner.getId goal.getId
    elabCommand (← `(#check @$spec))
    let test := mkIdent (goal.getId ++ `finitePredicate)
    let args ← (← symbolic.uninterpretedParamIdents).mapM fun id => `(namedArgument| ($id := $sortsTerm.$id))
    elabCommand (← `(noncomputable def $test : Prop := by
      classical
      exact $pred $args:namedArgument* $th))
    let evaluate ← `(@decide $test (by
      unfold $test $pred
      dsimp only [instIsSubReaderOfRefl.readFrom_id]
      first
      | infer_instance
      | with_unfolding_all infer_instance
      | (conv => arg 1; whnf); with_unfolding_all infer_instance))
    let label : Term := quote s!"inveil theorem_goal {goal.getId} "
    let cmd ← `(open scoped Veil.ModelChecker.Refinement.FiniteTheorem in #eval $label ++ toString $evaluate)
    if ← elaboratesCleanly (← `(open scoped Veil.ModelChecker.Refinement.FiniteTheorem in
        def $(mkIdent (goal.getId ++ `finiteDecision)) : Bool := $evaluate)) then
      elabCommand cmd
    else
      IO.println s!"inveil theorem_goal {goal.getId} no_decision"

/-- Build `mod`'s executable model where none is built: Veil's own extraction
(`#gen_executable`'s), else its partial one (`extractPartial`); for a model
with fields the checker cannot tell apart, the partial one with the windowed
enumerations in scope. Where the windowed enumerations are declared (an
explicit check's source), a model whose plain extractions cannot execute it
(a pick, a guard or a condition over a type with no finite enumeration) is
extracted windowed instead, and marked (`windowedExtractionMarker`); one that
executes exactly without a window keeps doing so. -/
def extractExecutable (mod : Veil.Module) (allowWindow : Bool := true) : CommandElabM Unit := do
  if (← getEnv).contains (mod.name ++ `enumerableTransitionSystem) then return
  unless (← liftTermElabM (closureFields mod)).isEmpty do
    unless allowWindow do throwError "{mod.name} needs windowed extraction"
    extractPartial mod true
    return
  let plain : CommandElabM Unit := do
    Extract.runGenExtractCommand mod
    for cmd in ← Extract.Module.assembleEnumerableTransitionSystem mod do
      elabVeilCommand cmd
  unless (← getEnv).contains Window.preludeAxiom do
    plain
    return
  if ← attemptExtraction mod plain then return
  if ← attemptExtraction mod (extractPartial mod false) then return
  unless allowWindow do throwError "{mod.name} could not be extracted without windowed enumeration"
  extractPartial mod true
  elabCommand (← `(def $(mkIdent (`_root_ ++ windowedExtractionMarker mod.name)) : Unit := ()))

elab_rules : command
  | `(#refinement_partial_executable) => do
    let mod ← getCurrentModule
    mod.throwIfSpecNotFinalized
    if (← getEnv).contains (mod.name ++ `enumerableTransitionSystem) then return
    -- A windowed model is extracted where its check's file declares the
    -- windowed enumerations, never in the model's own part:
    -- one with fields the checker cannot tell apart, and one whose partial
    -- extraction cannot execute it without a window (undone here).
    unless (← liftTermElabM (closureFields mod)).isEmpty do return
    discard <| attemptExtraction mod (extractPartial mod false)

/-- Build the executable model of the exported module whose namespace is current, as
instance elaboration does when it first needs it, but here: after the model's own source, where
the namespaces that source opened (for the types a finite counterpart defines itself) are still
open. A check file that declares an instance later, in a file of its own, reuses it. The checker
runs it after a finite counterpart and its port map (`VeilRefinement.PortMap`). -/
syntax "#refinement_extract" : command

elab_rules : command
  | `(#refinement_extract) => do
    let some mod := findExportedModule? (← getEnv) (← getCurrNamespace)
      | throwError "#refinement_extract: {← getCurrNamespace} is not an exported Veil module"
    mod.throwIfSpecNotFinalized
    -- A model with fields the checker cannot tell apart is extracted too: a
    -- check on it refuses a breadth-first search (`run`), and walks it.
    unless (← getEnv).contains (mod.name ++ `enumerableTransitionSystem) do
      localEnv.modifyModule (fun _ => mod)
      extractExecutable mod

register_option refinement.requireExact : Bool := {
  defValue := false
  descr := "Require exact extraction for a model with executable support."
}

/-- Instantiate a finalized protocol for executable checks. A model can use a finite window
for fields, choices and predicates that cannot be executed exactly; `refinement.requireExact`
refuses any instance backed by the window. -/
private def elabModelInstance (mod : Veil.Module) (ns : Name) (inst thTerm : Term) : CommandElabM Unit := do
  localEnv.modifyModule (fun _ => mod)
  mod.throwIfSpecNotFinalized
  let requireExact := refinement.requireExact.get (← getOptions)
  -- A model with fields the checker cannot tell apart (`closureFields`) runs
  -- windowed (`VeilRefinement.Window`): extracted with the windowed
  -- enumerations in scope, its states hashed by their fields' values on the
  -- window's points, its steps that leave the window disabled. Every other
  -- exhaustive search refuses it itself (`requireFiniteFields`).
  -- So, as a fallback, does a model whose plain extraction cannot execute it
  -- (`windowedExtraction`), an instance that gives a sort a type with no
  -- finite enumeration, and one whose assumptions or safety clauses cannot
  -- be decided without the window (below). A model that executes exactly
  -- without a window runs as it is.
  let hybrid ← liftTermElabM (closureFields mod)
  -- A field over a type with no finite enumeration that is written only at
  -- points stays a map the checker tells apart (`closureFields`), but has no
  -- decidable equality: such a model is never an abstract one (`stateDecEq`).
  let anyHybrid ← liftTermElabM (hybridFields mod)
  -- With the module's scoped declarations active (the instances Veil
  -- declares for its state, its enum sorts'): a check file may reopen the
  -- module inside a namespace of its own (an auto session's), where they are not.
  activateScoped mod.name
  -- Outside an explicit check (no window prelude: a safety search, say), the guard's refusal,
  -- which names the fields and the writes, before the prelude's.
  unless hybrid.isEmpty || (!requireExact && (← getEnv).contains Window.preludeAxiom) do
    requireFiniteFields mod "executable model instance"
  unless hybrid.isEmpty do requireWindowPrelude mod.name
  unless (← getEnv).contains (mod.name ++ `enumerableTransitionSystem) do
    -- Extraction belongs to the model, even when a profile reopens it
    -- inside its own namespace to isolate finite-instance declarations.
    withScope (fun scope => { scope with currNamespace := mod.name }) do
      extractExecutable mod (allowWindow := !requireExact)
  let extractWindowed ← liftTermElabM (windowedExtraction mod)
  if extractWindowed then
    if requireExact then
      throwError "{mod.name} was extracted with windowed enumeration"
    requireWindowPrelude mod.name
  let qualify := fun n => mkIdent (mod.name ++ n)
  let q := fun n => mkIdent (`_root_ ++ ns ++ n)
  elabCommand (← `(abbrev $(q `inst) : $(qualify `Instantiation) := $inst))
  let paramNames := (← mod.uninterpretedParamIdents).map (·.getId)
  let args ← paramNames.mapM fun n => `($(q `inst).$(mkIdent n))
  -- The sorts the instance instantiates with a type that has no finite
  -- enumeration (`Int`, `Nat`, a list, a record with one): they make the
  -- check windowed, whatever the model's own fields.
  let windowedSorts ← if requireExact then pure #[] else liftTermElabM do
    (paramNames.zip args).filterMapM fun (n, arg) => do
      return if ← unboundedType (← Term.elabTerm arg none) then some n else none
  let sortWindowed := extractWindowed || !windowedSorts.isEmpty
  if sortWindowed then requireWindowPrelude mod.name
  -- A windowed model's sort instantiated by a structure with no finite
  -- enumeration of its own, or by a type built from one (a list of
  -- records), is enumerated through its components' windows: each such
  -- structure, innermost first, gets one in this check's file
  -- (`windowStructureEnumeration`).
  if sortWindowed then
    for arg in args do
      let structures ← liftTermElabM do
        windowedStructures (← Meta.whnfR (← Term.elabTerm arg none))
      for c in structures do
        let missing ← liftTermElabM do
          let cls ← Meta.mkAppM ``Veil.Enumeration #[mkConst c]
          return (← Meta.synthInstance? cls).isNone
        if missing then windowStructureEnumeration c
  elabCommand (← `(abbrev $(q `Theory) := $(qualify `Theory) $args*))
  -- Skip runtime evaluation only for a proof about the selected instance.
  let witnessed ← liftTermElabM (witnessedTheory? mod.name thTerm)
  let assumptionsProved ← if witnessed.isSome then pure true
    else if requireExact then hasConfiguredAssumptions mod inst thTerm
    else pure false
  elabCommand (← `(abbrev $(q `State) := $(qualify `State) ($(qualify `FieldConcreteType) $args*)))
  elabCommand (← `(abbrev $(q `View) := $(qualify `State) ($(qualify `FieldAbstractType) $args*)))
  -- An assumption or safety clause that cannot be decided without the
  -- window (a quantifier over `Int`, a list) makes the check windowed: it
  -- is then decided over the window.
  let conditionsWindowed ← if requireExact || sortWindowed || !(← getEnv).contains Window.preludeAxiom then pure false else do
    let mut probes : Array (TSyntax `command) := #[]
    for a in (if assumptionsProved then #[] else mod.assumptions) do
      probes := probes.push (← `(example : ∀ th : $(q `Theory), Decidable ($(qualify a.name) th) :=
        fun _ => inferInstance))
    for a in mod.safeties do
      probes := probes.push (← `(example : ∀ (th : $(q `Theory)) (st : $(q `State)),
        Decidable ($(qualify a.name) th st) := fun _ _ => inferInstance))
    probes.anyM fun cmd => return !(← elaboratesCleanly cmd)
  let windowed := sortWindowed || conditionsWindowed
  if windowed then requireWindowPrelude mod.name
  let reads ← mod.mutableComponents.mapM fun sc => do
    let label := qualify (`State ++ `Label ++ sc.name)
    `(Lean.Parser.Term.structInstField| $(mkIdent sc.name):ident :=
      ($(qualify `instFieldRepresentation) $args* $label).get st.$(mkIdent sc.name))
  let writes ← mod.mutableComponents.mapM fun sc => do
    let label := qualify (`State ++ `Label ++ sc.name)
    `(Lean.Parser.Term.structInstField| $(mkIdent sc.name):ident :=
      writeField ($(qualify `instFieldRepresentation) $args* $label) st.$(mkIdent sc.name))
  elabCommand (← `(def $(q `toView) (st : $(q `State)) : $(q `View) := { $reads:structInstField,* }))
  elabCommand (← `(def $(q `fromView) (st : $(q `View)) : $(q `State) := { $writes:structInstField,* }))
  elabCommand (← `(abbrev $(q `Label) := $(qualify `Label) $args*))
  elabCommand (← `(abbrev $(q `inhabited) : Inhabited $(q `State) := $(qualify `instInhabitedStateFieldConcreteType)))
  -- Its state's equality, which only the abstract side of a check uses: a
  -- field the checker cannot tell apart has none (a walked model needs none).
  if anyHybrid.isEmpty then
    elabCommand (← `(abbrev $(q `stateDecEq) : DecidableEq $(q `State) := inferInstance))
  -- A windowed state's hash: Veil's (constant over a field it cannot tell
  -- apart) mixed with each such field's values on the window's points.
  let arity := fun (sc : StateComponent) => sc.domainTerms.size
  let compared := mod.mutableComponents.filter fun sc => hybrid.contains sc.name && arity sc ≤ 3
  if windowed then
    elabCommand (← `(abbrev $(q `veilHash) : Hashable $(q `State) := inferInstance))
    let parts ← compared.mapM fun sc => do
      let f := mkIdent (`v ++ sc.name)
      let h := mkIdent (`Veil.ModelChecker.Refinement.Window ++ (Name.mkSimple s!"hash{arity sc}"))
      `($h $f)
    elabCommand (← `(abbrev $(q `stateHash) : Hashable $(q `State) := ⟨fun st =>
      let $(mkIdent `v) := $(q `toView) st
      [$parts,*].foldl mixHash (@hash _ $(q `veilHash) st)⟩))
    -- Whether a step stayed inside the window: no field changed at a point
    -- just outside it, and no value left it.
    let checks ← (mod.mutableComponents.filter (arity · ≤ 3)).mapM fun sc => do
      let same := mkIdent (`Veil.ModelChecker.Refinement.Window ++ (Name.mkSimple s!"same{arity sc}"))
      `($same a.$(mkIdent sc.name) b.$(mkIdent sc.name))
    elabCommand (← `(def $(q `stepAllowed) (pre post : $(q `State)) : Bool :=
      let a := $(q `toView) pre
      let b := $(q `toView) post
      [$checks,*].all id))
    -- Each such field flattened to a table of its values on the window
    -- (`Window.flat1` …), after each step and at the start: no state holds
    -- a closure that wraps every write before it.
    let flats ← compared.filterMapM fun sc => do
      if arity sc == 0 then return none
      let label := qualify (`State ++ `Label ++ sc.name)
      let flat := mkIdent (`Veil.ModelChecker.Refinement.Window ++ (Name.mkSimple s!"flat{arity sc}"))
      let get := mkIdent (`Veil.ModelChecker.Refinement.Window ++ (Name.mkSimple s!"Table{arity sc}") ++ `getOr)
      some <$> `(Lean.Parser.Term.structInstField| $(mkIdent sc.name):ident :=
        writeField ($(qualify `instFieldRepresentation) $args* $label)
          ($get ($flat $(mkIdent (`v ++ sc.name))) $(mkIdent (`b ++ sc.name))))
    if flats.isEmpty then
      elabCommand (← `(def $(q `flatten) (_base st : $(q `State)) : $(q `State) := st))
    else
      elabCommand (← `(def $(q `flatten) (base st : $(q `State)) : $(q `State) :=
        let $(mkIdent `v) := $(q `toView) st
        let $(mkIdent `b) := $(q `toView) base
        { st with $flats:structInstField,* }))
  for (nm, cls, ty) in (if windowed then [] else [(`stateHash, ``Hashable, `State)]) ++ [
      (`stateJson, ``ToJson, `State), (`theoryJson, ``ToJson, `Theory),
      (`labelJson, ``ToJson, `Label), (`labelRepr, ``Repr, `Label),
      -- How traces show them (`Trace.toJsonWithPicks`), and so how a recorded trace is replayed.
      (`stateDisplay, ``Display, `State), (`viewDisplay, ``Display, `View),
      (`theoryDisplay, ``Display, `Theory), (`labelDisplay, ``Display, `Label)] do
    elabCommand (← `(abbrev $(q nm) : $(mkIdent cls) $(q ty) := inferInstance))
  elabCommand (← `(def $(q `theory) : $(q `Theory) := $thTerm))
  let windowFields ← if windowed then do
    -- The window from the theory's numeric constants (and the setup's `Window.Config`).
    let consts ← (mod.immutableComponents.filter (·.domainTerms.size == 0)).mapM fun sc =>
      `(Veil.ModelChecker.Refinement.Window.IntConst.toInt? ($(q `theory)).$(mkIdent sc.name))
    elabCommand (← `(def $(q `window) : Veil.ModelChecker.Refinement.Window.Bounds :=
      Veil.ModelChecker.Refinement.Window.Bounds.derive ([$consts,*].filterMap id) inferInstance))
    let clauses ← liftTermElabM (Windowed.clausesJson mod windowedSorts.toList)
    let skipped := mod.mutableComponents.filter fun sc => hybrid.contains sc.name && arity sc > 3
    let info := Json.mkObj [("compared_on_window", toJson (compared.map (·.name.toString)).toList),
      ("windowed_sorts", toJson (windowedSorts.map (·.toString)).toList),
      ("not_compared", toJson (skipped.map (·.name.toString)).toList), ("clauses", clauses)]
    pure (some (← `((Lean.Json.parse $(quote info.compress)).toOption.getD .null)))
  else pure none
  -- A windowed model's theory assumptions are not evaluated over the window
  -- (a quantifier over a windowed sort would be relativized, and slow): the
  -- instance satisfies them exactly, which admission checks.
  let assumptions ← (if windowed || assumptionsProved then #[] else mod.assumptions).mapM fun a =>
    `(TheoryProperty.mk (name := $(quote a.name))
      (property := fun th => $(qualify a.name) th))
  let constraints ← mod.stateConstraints.mapM fun a =>
    `(SafetyProperty.mk (name := $(quote a.name))
      (property := fun th st => $(qualify a.name) th st))
  let safeties ← mod.safeties.mapM fun a =>
    `(SafetyProperty.mk (name := $(quote a.name))
      (property := fun th st => $(qualify a.name) th st))
  let terminatingProp ← match mod.terminations[0]? with
    | some a => `(SafetyProperty.mk (name := $(quote a.name))
        (property := fun th st => $(qualify a.name) th st))
    | none => `(default)
  elabCommand (← `(def $(q `params) : SearchParameters $(q `Theory) $(q `State) := {
    assumptions := [$assumptions,*], invariants := [], stateConstraints := [$constraints,*],
    terminating := $terminatingProp, earlyTerminationConditions := [] }))
  let arms ← mod.actions.mapM fun a => do
    let wildcards ← a.params.mapM fun _ => `(term| _)
    `(matchAltExpr| | $(qualify (`Label ++ a.name)) $wildcards* => $(quote a.name))
  elabCommand (← `(def $(q `kind) : $(q `Label) → Name := fun label => match label with $arms:matchAlt*))
  let description := (← liftCoreM <| PrettyPrinter.ppTerm inst).pretty
  let theoryDescription := (← liftCoreM <| PrettyPrinter.ppTerm thTerm).pretty
  let rawSystem ← `(letI : LogSwitch := ⟨false⟩; $(qualify `enumerableTransitionSystem) $args* $(q `theory))
  let rawPicks ← `(letI : LogSwitch := ⟨true⟩; $(qualify `pickSource) $args* $(q `theory))
  let key ← `(fun (st : $(q `State)) => @hash _ $(q `stateHash) st)
  let system ← if windowed then
      `(letI : Inhabited $(q `State) := $(q `inhabited)
        windowRestrict $(q `kind) $(q `stepAllowed) $key $(q `flatten) $rawSystem)
    else pure rawSystem
  let picks ← if windowed then
      `(letI : Inhabited $(q `State) := $(q `inhabited)
        windowRestrictPicks $(q `stepAllowed) $key $(q `flatten) $rawPicks)
    else pure rawPicks
  let base ← `(term| {
    th := $(q `theory)
    system := $system
    pickSource := $picks
    params := $(q `params)
    kind := $(q `kind)
    names := $(quote (mod.actions.toList.map (·.name)))
    description := $(quote description)
    theoryDescription := $(quote theoryDescription)
    properties := [$safeties,*]
    hybridFields := $(quote hybrid.toList) })
  let modelTy ← `(Model $(q `Theory) $(q `State) $(q `Label))
  let value ← match windowFields with
    | some info => do
      let windowAssumptions ← (if assumptionsProved then #[] else mod.assumptions).mapM fun a =>
        `(TheoryProperty.mk (name := $(quote a.name)) (property := fun th => $(qualify a.name) th))
      let havocs ← windowHavocTerms mod ns paramNames args
      `(term| { ($base : $modelTy) with
        window := some $(q `window)
        windowInfo := $info
        windowAssumptions := [$windowAssumptions,*]
        windowHavocs := [$havocs,*] })
    | none => pure base
  elabCommand (← `(def $(q `model) : Model $(q `Theory) $(q `State) $(q `Label) := $value))
  if requireExact then
    -- An enumeration already in scope can satisfy extraction without taking the
    -- window fallback, so check the actual specialized model as well.
    let axioms ← liftCoreM <| collectAxioms (ns ++ `model)
    if axioms.contains Window.preludeAxiom then
      throwError "The executable instance of {mod.name} uses windowed enumeration"
  modifyEnv (instanceModules.addEntry · (ns, mod.name))

/-- Elaborate an instance for one check, then run the command with that instance in scope.
Scoped enumerations activated during one check remain local to it. -/
def withModelInstance (inst thTerm : Term) (k : Name → CommandElabM α)
    (preferExact : Bool := false) (module? : Option Veil.Module := none) : CommandElabM α := do
  let mod ← match module? with
    | some mod => pure mod
    | none => do
      let current ← getCurrentModule
      pure ((findExportedModule? (← getEnv) current.name).getD current)
  let parent ← getCurrNamespace
  let env ← getEnv
  let name := fun i : Nat => parent ++ Name.mkSimple s!"inveilModel{i}"
  let mut i := 0
  while env.contains (name i) || env.isNamespace (name i) do i := i + 1
  let ns := name i
  let build := if module?.isSome then
      withScope (fun scope => { scope with currNamespace := mod.name }) (elabModelInstance mod ns inst thTerm)
    else elabModelInstance mod ns inst thTerm
  Lean.pushScope
  try
    if refinement.requireExact.get (← getOptions) then
      withScope (fun scope => { scope with opts := scope.opts.set `Elab.async false }) build
    else if preferExact then
      let exact := withScope (fun scope =>
        { scope with opts := scope.opts.set `Elab.async false |>.set `refinement.requireExact true }) build
      unless ← attemptExtraction mod exact do build
    else build
    k ns
  finally
    Lean.popScope

/-- Build a named refinement endpoint in the owning protocol's scope. -/
def declareModelInstance (mod : Veil.Module) (ns : Name) (inst thTerm : Term) : CommandElabM Unit := do
  Lean.pushScope
  try
    withScope (fun scope => { scope with currNamespace := mod.name }) do
      elabModelInstance mod ns inst thTerm
  finally
    Lean.popScope

/-- A refinement endpoint may declare its instance here or reuse an earlier one. -/
declare_syntax_cat refinementEndpoint
syntax ident (atomic(term:max term:max))? : refinementEndpoint

private def elabRefinementEndpoint : TSyntax `refinementEndpoint → CommandElabM Ident
  | `(refinementEndpoint| $endpoint:ident $[$instTerm:term $thTerm:term]?) => do
    let some inst := instTerm | return endpoint
    let some thy := thTerm | throwUnsupportedSyntax
    let modulePrefix := endpoint.getId.getPrefix
    if modulePrefix.isAnonymous then
      throwErrorAt endpoint "An inline refinement instance must name its module, e.g. Model.Small"
    let instType ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom endpoint (modulePrefix ++ `Instantiation))
    let moduleName := instType.getPrefix
    let env ← getEnv
    let current := (← localEnv.get).currentModule.filter (·.name == moduleName)
    let some mod := findExportedModule? env moduleName <|> current <|> (← globalEnv.get).modules[moduleName]?
      | throwErrorAt endpoint "No finalized Veil module {moduleName}; export it before importing it elsewhere"
    let endpointName := endpoint.getId
    let root := `_root_
    let parent ← getCurrNamespace
    let ns := if root.isPrefixOf endpointName then endpointName.replacePrefix root .anonymous
      else parent ++ endpointName
    declareModelInstance mod ns inst thy
    return mkIdentFrom endpoint (`_root_ ++ ns)
  | _ => throwUnsupportedSyntax

/-- Lean checks the projection's record literal for missing, duplicate and
incorrectly typed abstract fields. -/
syntax "refinement " ident " : " refinementEndpoint " => " refinementEndpoint " { "
  "state_map " ident " => " term " }" : command

/-- `body`, a map's `state_map` body or relation clause over the concrete binder `s` and the
theory binder `th`, as the instance `c` reads it: on a finite counterpart through its port map,
`s.X` through its field entries (an argument that is an immutable field read from the instance's
theory) and `th.X` through its theory entries; on the concrete model unchanged. -/
def portMapBody (c : Ident) (s : Syntax) (th : Name) (body : Syntax) : CommandElabM Syntax := do
  match ← portMapOfInstance? c with
  | some info =>
    let body ← portRewrite info false s body (mkIdent (c.getId ++ `theory))
    portRewrite info true (mkIdent th) body
  | none => pure body

/-- The module whose instance `inst` (as a `refinement` command names it) is. -/
def moduleOfInstance? (inst : Ident) : CommandElabM (Option Name) := do
  let some full ← (try some <$> liftCoreM (realizeGlobalConstNoOverload (mkIdent (inst.getId ++ `model)))
      catch _ => pure none) | return none
  return (instanceModules.getState (← getEnv)).find? full.getPrefix

/-- `cmd` with the scoped declarations of the modules of instances `c` and `a`
open (their enum sorts' instances, which a map body may need): a check file
inside a namespace of its own (an auto session's) does not open them. -/
def withInstanceScopes (c a : Ident) (cmd : Syntax) : CommandElabM Unit := do
  for mod in (← moduleOfInstance? c).toList ++ (← moduleOfInstance? a).toList do activateScoped mod
  elabCommand cmd

/-- Refuse an abstract instance `a` whose states have no decidable equality: a
module instance with fields the checker cannot tell apart declares none (`stateDecEq`), and a check compares abstract states. -/
def requireAbstractEquality (a : Ident) : CommandElabM Unit := do
  let found ← try
      discard <| liftCoreM <| realizeGlobalConstNoOverload (mkIdent (a.getId ++ `stateDecEq)); pure true
    catch _ => pure false
  unless found do
    throwError "refinement: the abstract instance {a} has no decidable state equality: its module has a field \
      over a type with no finite enumeration (such as Int or Nat), which a check cannot compare. Give the \
      abstract model's fields finite sorts (only the concrete model may be walked without them)."

/-- The state map `R : C.State → A.State` of `refinement R : C => A`, whose body reads the concrete
view as `s` and the instance's theory as `th` (`StateMap.theoryBinder`), and its check. -/
def elabStateMapRefinement (name c a : Ident) (s : Syntax) (th : Name) (body : Syntax) : CommandElabM Unit := do
  requireAbstractEquality a
  let body : Term := ⟨← portMapBody c s th body⟩
  let cq := fun n => mkIdent (c.getId ++ n)
  let aq := fun n => mkIdent (a.getId ++ n)
  withInstanceScopes c a (← `(def $name : $(cq `State) → $(aq `State) := fun raw =>
    $(aq `fromView) (let $(mkIdent th):ident := $(cq `theory); let $(⟨s⟩):ident := $(cq `toView) raw;
      ($body : $(aq `View)))))
  let check := mkIdent (name.getId ++ `check)
  withInstanceScopes c a (← `(def $check (cfg : Config := {}) (exec : Execution := {}) : IO Json :=
    let _ : DecidableEq $(aq `State) := $(aq `stateDecEq)
    let _ : Hashable $(cq `State) := $(cq `stateHash)
    let _ : Hashable $(aq `State) := $(aq `stateHash)
    let _ : Display $(cq `State) := $(cq `stateDisplay)
    let _ : Display $(aq `State) := $(aq `stateDisplay)
    let _ : Display $(cq `Theory) := $(cq `theoryDisplay)
    let _ : Display $(aq `Theory) := $(aq `theoryDisplay)
    let _ : Display $(cq `Label) := $(cq `labelDisplay)
    let _ : Display $(aq `Label) := $(aq `labelDisplay)
    run $(cq `model) $(aq `model) $name cfg exec
      (equal := fun x y => decide
        ($(aq `fromView) ($(aq `toView) x) = $(aq `fromView) ($(aq `toView) y)))
      (key := fun x => hash ($(aq `fromView) ($(aq `toView) x)))))
  let full ← liftCoreM <| realizeGlobalConstNoOverload check
  modifyEnv (refinementChecks.addEntry · full)

elab_rules : command
  | `(refinement $name:ident : $c:refinementEndpoint => $a:refinementEndpoint { state_map $s:ident => $body:term }) => do
    let c ← elabRefinementEndpoint c
    let a ← elabRefinementEndpoint a
    elabStateMapRefinement name c a s `th body

/-- The same, with the state map declared once by `refinement_map NAME c => …`
and shared by every instance and check that names it. -/
syntax "refinement " ident " : " refinementEndpoint " => " refinementEndpoint " using " ident : command

elab_rules : command
  | `(refinement $name:ident : $c:refinementEndpoint => $a:refinementEndpoint using $m:ident) => do
    let c ← elabRefinementEndpoint c
    let a ← elabRefinementEndpoint a
    let map ← findStateMap m
    if let some (abinder, clauses) := map.relation? then
      requireAbstractEquality a
      let cq := fun n => mkIdent (c.getId ++ n)
      let aq := fun n => mkIdent (a.getId ++ n)
      let th := map.theoryBinder
      let clauses ← clauses.mapM fun (n, body) => return (n, ← portMapBody c map.binder th body)
      let entries ← clauses.mapM fun (n, body) =>
        `(($(quote n), fun cr ar =>
          let $(mkIdent th):ident := $(cq `theory)
          let $(⟨map.binder⟩):ident := $(cq `toView) cr
          let $(⟨abinder⟩):ident := $(aq `toView) ar
          (decide ($(⟨body⟩):term))))
      let relName := mkIdent (name.getId ++ `relation)
      withInstanceScopes c a (← `(def $relName : Relational.Relation $(cq `State) $(aq `State) := { clauses := [$entries,*] }))
      elabCommand (← `(def $name : $(cq `State) → $(aq `State) → Bool := ($relName).holds))
      let check := mkIdent (name.getId ++ `check)
      elabCommand (← `(def $check (cfg : Config := {}) (exec : Execution := {}) : IO Json :=
        let _ : DecidableEq $(aq `State) := $(aq `stateDecEq)
        let _ : Inhabited $(aq `State) := $(aq `inhabited)
        let _ : Hashable $(cq `State) := $(cq `stateHash)
        let _ : Hashable $(aq `State) := $(aq `stateHash)
        let _ : Display $(cq `State) := $(cq `stateDisplay)
        let _ : Display $(aq `State) := $(aq `stateDisplay)
        let _ : Display $(cq `Theory) := $(cq `theoryDisplay)
        let _ : Display $(aq `Theory) := $(aq `theoryDisplay)
        let _ : Display $(cq `Label) := $(cq `labelDisplay)
        let _ : Display $(aq `Label) := $(aq `labelDisplay)
        runRelation $(cq `model) $(aq `model) $relName
          (fun x y => decide ($(aq `fromView) ($(aq `toView) x) = $(aq `fromView) ($(aq `toView) y)))
          (fun x => hash ($(aq `fromView) ($(aq `toView) x))) cfg exec))
      let full ← liftCoreM <| realizeGlobalConstNoOverload check
      modifyEnv (refinementChecks.addEntry · full)
      modifyEnv (relationalChecks.addEntry · full)
    else
      elabStateMapRefinement name c a map.binder map.theoryBinder map.body

/-- Print the result as JSON. With `violationIsError`, a violation or an error fails.
`#eval report (NAME.check cfg)` runs a check interpreted only, as `#check_refinement` once did. -/
def report (run : IO Json) (violationIsError : Bool := true) : IO Unit := do
  let result ← run
  IO.println result.pretty
  if violationIsError && (result.getObjValD "result" == .str "refinement_violation" ||
      result.getObjValD "result" == .str "found_violation" ||
      result.getObjValD "error" != .null) then
    throw (IO.userError "Refinement check failed (see diagnostics above)")

/-- Check refinement `name` with an optional `Config` and report the JSON result,
interpreted, compiled to a native checker, or both in turn (`refinement.execution`,
see `VeilRefinement.Native`). -/
syntax "#check_refinement " ident (term:max)? : command

elab_rules : command
  | `(#check_refinement $name:ident $[$cfg:term]?) => do
    let cfg ← match cfg with | some t => pure t | none => `({})
    let check := mkIdent (name.getId ++ `check)
    let full ← liftCoreM <| realizeGlobalConstNoOverload check
    unless (refinementChecks.getState (← getEnv)).contains full do
      throwError "{name} is not a refinement declared with `refinement`"
    -- Its name as resolved here, which nothing declared later can capture.
    Native.elabCheck (mkIdent (`_root_ ++ full)) cfg

/-- Run refinement ``name``'s check once, interpreted, on what ``exec`` asks
for instead of a search (`Execution.replay`, `Execution.realise`). -/
def runOnce (name : Ident) (cfg : Term) (exec : Execution) : CommandElabM Json := do
  let full ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (name.getId ++ `check))
  unless (refinementChecks.getState (← getEnv)).contains full do
    throwError "{name} is not a refinement declared with `refinement`"
  let config ← liftTermElabM <| Native.evalConfig cfg
  let check ← liftTermElabM <| Native.evalCheck (mkIdent (`_root_ ++ full))
  check config exec

/-- The JSON in ``path``, a file the trusted caller wrote. -/
def readJson (path : String) : CommandElabM Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throwError "{path} is not JSON: {e}"

/-- Replay the trace in ``path`` (a recorded counterexample) on refinement
``name``'s concrete instance and read the refinement obligation along it
(`Replay.refinement`). Prints one JSON line. -/
syntax "#replay_refinement " ident (term:max)? str : command

elab_rules : command
  | `(#replay_refinement $name:ident $[$cfg:term]? $path:str) => do
    let cfg ← match cfg with | some t => pure t | none => `({})
    IO.println (← runOnce name cfg { replay := some (← readJson path.getString) }).compress

/-- Realise the abstract trace in ``path`` (a counterexample of the abstract
model, as its check records it) in refinement ``name``'s concrete instance, for
at most ``ms`` milliseconds (`Replay.realise`). Prints one JSON line. -/
syntax "#realise_abstract_trace " ident (term:max)? str num : command

elab_rules : command
  | `(#realise_abstract_trace $name:ident $[$cfg:term]? $path:str $ms:num) => do
    let cfg ← match cfg with | some t => pure t | none => `({})
    let recorded ← readJson path.getString
    let deadline := (← IO.monoMsNow) + ms.getNat
    IO.println (← runOnce name cfg { realise := some (recorded, deadline) }).compress

private unsafe def evalReplayUnsafe (fn : Term) : TermElabM (Json → Json) := do
  let ty ← mkArrow (mkConst ``Json) (mkConst ``Json)
  let e ← Term.elabTermEnsuringType fn (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr (Json → Json) ty (← instantiateMVars e)

@[implemented_by evalReplayUnsafe]
opaque evalReplay (fn : Term) : TermElabM (Json → Json)

/-- Replay the trace in ``path`` on the current module instantiated with the
supplied types and theory, and read the module's invariant clauses (`invariant`, `safety`,
`trusted invariant`, as `#model_check` checks them) at each state
(`Replay.clauses`). Run inside the module, after `#gen_spec`. With `view`, the
trace records its states in the view encoding (`State (FieldAbstractType …)`, as
`#safety_bmc` does), and states are compared through `toView`. States, labels
and the theory are compared as traces show them (`Display`). With
`goal "name"`, read that safety clause at the last state. -/
syntax "#replay_model " term:max term:max str (&" view")? (&" goal" str)? : command
syntax "#replay_model " term:max str (&" view")? (&" goal" str)? : command

macro_rules
  | `(#replay_model $instTerm:term $path:str $[view%$view]? $[goal $goal:str]?) =>
    `(#replay_model $instTerm {} $path $[view%$view]? $[goal $goal]?)

elab_rules : command
  | `(#replay_model $instTerm:term $thTerm:term $path:str $[view%$view]? $[goal $goal:str]?) =>
    withModelInstance instTerm thTerm fun ns => do
      let mod ← getCurrentModule
      let qualify := fun n => mkIdent (`_root_ ++ mod.name ++ n)
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let clauses ← mod.invariants.mapM fun a =>
        `(SafetyProperty.mk (name := $(quote a.name)) (property := fun th st => $(qualify a.name) th st))
      let safeties := mod.safeties.toList.map (·.name)
      let safeties := match goal with
        | none => safeties
        | some g => safeties.filter (· == g.getString.toName)
      let stateDisplay ← if view.isSome then
          `(⟨fun st => ($(q `viewDisplay)).display ($(q `toView) st)⟩) else pure (q `stateDisplay)
      let fn ← `(fun (input : Json) =>
        let _ : Display $(q `State) := $stateDisplay
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        Replay.clauses $(q `model) [$clauses,*] input $(quote safeties) (safetyAtEnd := $(quote goal.isSome)))
      let replay ← liftTermElabM <| evalReplay fn
      IO.println (replay (← readJson path.getString)).compress

/-- Exact extraction is required: missing transitions could make an enabledness
atom false and change the fairness of the loop. -/
elab "#replay_lasso " goal:ident inst:term:max th:term:max path:str start:num : command => do
  let mod ← getCurrentModule
  unless mod.checkableTemporalProperties.any (·.name == goal.getId) do
    throwErrorAt goal "expected a checkable temporal property of this module"
  unless mod.verifiableTemporalProperties.any (·.name == goal.getId) do
    throwErrorAt goal "expected a temporal property with a proof obligation"
  if (← getEnv).contains (mod.name ++ `enumerableTransitionSystem) then
    throwError "temporal replay requires fresh complete extraction"
  Extract.runGenExtractCommand mod
  for cmd in ← Extract.Module.assembleEnumerableTransitionSystem mod do
    elabVeilCommand cmd
  withScope (fun s => { s with opts := s.opts.set `refinement.requireExact true }) do
    withModelInstance inst th fun ns => do
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let params ← mod.uninterpretedParamIdents
      let args ← params.mapM fun n => `($(q `inst).$n)
      let ast := mkIdent (`_root_ ++ mod.name ++ Veil.toTemporalAstName goal.getId)
      let fields := mkIdent (`_root_ ++ mod.name ++ `FieldConcreteType)
      let clauses ← mod.invariants.mapM fun a =>
        let prop := mkIdent (`_root_ ++ mod.name ++ a.name)
        `(SafetyProperty.mk (name := $(quote a.name)) (property := fun th st => $prop th st))
      let fn ← `(fun (input : Json) =>
        let _ : Display $(q `State) := $(q `stateDisplay)
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        let _ : DecidableEq $(q `State) := $(q `stateDecEq)
        Replay.checkLasso $(q `model) ($ast $(q `Theory) $(q `State) $args* ($fields $args*))
          [$clauses,*] input $(quote start.raw.isNatLit?.get!))
      let replay ← liftTermElabM <| evalReplay fn
      IO.println (replay (← readJson path.raw.isStrLit?.get!)).compress

private unsafe def evalWalkUnsafe (fn : Term) : TermElabM (Nat → IO Json) := do
  let ty ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``IO) (mkConst ``Json))
  let e ← Term.elabTermEnsuringType fn (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr (Nat → IO Json) ty (← instantiateMVars e)

@[implemented_by evalWalkUnsafe]
opaque evalWalk (fn : Term) : TermElabM (Nat → IO Json)

/-- Search settings shared with `#simulate`, plus a time limit and candidate clause selection. -/
structure SafetyWalkConfig where
  seed : Nat := 1
  numTraces : Nat := 0
  maxSteps : Nat := 100
  timeLimitMs : Nat := 300000
  allClauses : Bool := false
  deriving Inhabited

declare_command_config_elab elabSafetyWalkConfig SafetyWalkConfig where
  option clauses := fun cfg item => do
    item.checkNotBool
    match item.value.getId with
    | `safety => return { cfg with allClauses := false }
    | `all => return { cfg with allClauses := true }
    | _ => throwErrorAt item.value "expected 'safety' or 'all'"

/-- Run seeded random walks on the current module with the supplied types and theory.
Run after `#gen_spec`. The walks check `safety` clauses, plus candidate invariants with
`(clauses := all)`. They end after `numTraces` walks (0: no limit) of at most `maxSteps`
steps, or `timeLimitMs` milliseconds. The JSON result's `search_ms` counts the walks only. -/
syntax "#safety_walk " term:max (atomic(term:max))? Parser.Tactic.optConfig : command

elab_rules : command
  | `(#safety_walk $instTerm:term $[$thTerm:term]? $cfg:optConfig) => do
    let thy ← thTerm.getDM `({})
    let options ← elabSafetyWalkConfig cfg
    withModelInstance instTerm thy fun ns => do
      let mod ← getCurrentModule
      let qualify := fun n => mkIdent (`_root_ ++ mod.name ++ n)
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let checked := if options.allClauses then mod.checkableInvariants else mod.safeties
      let safeties ← checked.mapM fun a =>
        `(SafetyProperty.mk (name := $(quote a.name)) (property := fun th st => $(qualify a.name) th st))
      let identity ← if (← getEnv).contains (ns ++ `stateDecEq) then
          `(some ($(q `stateHash), $(q `stateDecEq)))
        else `(none)
      let fn ← `(fun (deadline : Nat) =>
        let _ : Display $(q `State) := $(q `stateDisplay)
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        Replay.walkSafety $(q `model) [$safeties,*] $(quote options.seed) $(quote options.numTraces)
          $(quote options.maxSteps) deadline $identity)
      let walk ← liftTermElabM <| evalWalk fn
      let opts ← getOptions
      Native.markSearchStarted opts
      let absolute ← Native.monoDeadline (Native.refinement.deadline.get opts)
      let start ← IO.monoMsNow
      let relative := start + options.timeLimitMs
      let found ← walk (min relative (absolute.getD relative))
      IO.println (found.setObjVal! "search_ms" (toJson ((← IO.monoMsNow) - start))).compress

private unsafe def evalCtiUnsafe (fn : Term) : TermElabM (Json → Json → Nat → IO Json) := do
  let json := mkConst ``Json
  let ty ← mkArrow json (← mkArrow json (← mkArrow (mkConst ``Nat) (mkApp (mkConst ``IO) json)))
  let e ← Term.elabTermEnsuringType fn (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr (Json → Json → Nat → IO Json) ty (← instantiateMVars e)

@[implemented_by evalCtiUnsafe]
opaque evalCti (fn : Term) : TermElabM (Json → Json → Nat → IO Json)

/-- A value of a CTI's theory as Lean text: a natural number or a Boolean,
nothing else (the text goes into a term). -/
private def ctiScalar (j : Json) : Except String String :=
  match j with
  | .bool b => pure (toString b)
  | _ => match j.getNat? with
    | .ok n => pure (toString n)
    | .error _ => throw s!"a theory value that is not a number or a Boolean: {j.compress}"

/-- The components of an argument tuple of a CTI's theory, as its `Display`
shows it: one value, or, for several arguments, the `Repr` of their tuple
(`"(0, 1)"`, `"((0, 1), 2)"` for three), each component a number or a Boolean. -/
private def ctiTuple (j : Json) : Except String (Array String) :=
  match j with
  | .str s =>
    let parts := ((s.replace "(" "").replace ")" "").splitOn ","
    parts.toArray.mapM fun part =>
      let p := part.trimAscii.toString
      if p == "true" || p == "false" then pure p
      else match p.toNat? with
        | some n => pure (toString n)
        | none => throw s!"an argument tuple that is not of numbers and Booleans: {s}"
  | other => return #[← ctiScalar other]

/-- The CTI's theory ``th`` (its JSON, a record as `Display` shows a theory) as
a term of `mod`'s `Theory`, built from numbers and Booleans only: an individual
its value; a relation (a set of argument tuples) the disjunction of its
members; a function (a map from argument tuples) an `if` chain over its
entries. -/
private def ctiTheory (mod : Module) (th : Json) : Except String String := do
  let some (_, recorded) := ValueDisplay.record? th
    | throw s!"the CTI's theory is not a record: {th.compress}"
  let mut fields : Array String := #[]
  for sc in mod.immutableComponents do
    let some (_, value) := recorded.find? (·.1 == sc.name.toString)
      | throw s!"the CTI's theory has no field {sc.name}"
    let arity := sc.domainTerms.size
    let xs := (List.range arity).map (s!"x{·}")
    let tuple (key : Json) : Except String String := do
      let args ← ctiTuple key
      unless args.size == arity do throw s!"{sc.name}: an argument tuple of {args.size} values, not {arity}"
      let parts := (xs.zip args.toList).map fun (x, a) => s!"{x} == {a}"
      return "(" ++ " && ".intercalate parts ++ ")"
    let body ← if arity == 0 then ctiScalar value else match sc.kind, ValueDisplay.collection? value with
      | .relation, some ("set", members) =>
        let cases ← members.mapM tuple
        pure (" || ".intercalate (cases.toList ++ ["false"]))
      | .relation, _ => throw s!"{sc.name}: a relation that is not a set: {value.compress}"
      | _, some ("map", entries) =>
        let mut text := "default"
        for e in entries.reverse do
          text := s!"if {← tuple (e.getObjValD "key")} then {← ctiScalar (e.getObjValD "value")} else {text}"
        pure text
      | _, _ => throw s!"{sc.name}: a function that is not a map: {value.compress}"
    fields := fields.push (s!"{sc.name} := " ++ (if arity == 0 then body else s!"fun {" ".intercalate xs} => {body}"))
  return if fields.isEmpty then "{ }" else "{ " ++ ", ".intercalate fields.toList ++ " }"

/-- Whether the counterexample to induction in ``path`` (Veil's structured
CTI: `instantiation`, `theory`, `preState` in the view encoding, `label`) is
reachable, for at most ``ms`` milliseconds (`Replay.reachCti`), on the
instance it gives, rebuilt from its sort sizes (`Fin n` only) and its theory
(`ctiTheory`). Run inside the module, after `#gen_spec`. Prints one JSON line,
with the instance as Lean terms (`instance.sorts`, `instance.theory`). -/
syntax "#cti_reach " str num : command

elab_rules : command
  | `(#cti_reach $path:str $ms:num) => do
    let cti ← readJson path.getString
    let current ← getCurrentModule
    let mod := (findExportedModule? (← getEnv) current.name).getD current
    let refuse := fun (reason : String) => IO.println (Json.mkObj [("kind", "cti_reach"),
      ("result", "not_applicable"), ("reason", toJson reason)]).compress
    -- A breadth-first search over states it cannot tell apart could merge them.
    let hybrid ← liftTermElabM (closureFields mod)
    unless hybrid.isEmpty do
      return ← refuse s!"the model's field(s) {hybrid.toList} take an argument of a type with no finite \
        enumeration: its states cannot be searched exhaustively"
    if ← liftTermElabM (windowedExtraction mod) then
      return ← refuse "the model picks or quantifies over a type with no finite enumeration (Int, Nat, a \
        list): it runs only windowed, in an explicit check"
    let mut sorts : Array String := #[]
    for n in (← mod.uninterpretedParamIdents).map (·.getId) do
      match (cti.getObjValD "instantiation").getObjValD n.toString with
      | .str s =>
        match s.splitOn " " with
        | ["Fin", size] =>
          match size.toNat? with
          | some k => if k ≥ 1 then sorts := sorts.push s!"{n} := Fin {k}" else return ← refuse s!"sort {n} is empty"
          | none => return ← refuse s!"sort {n} is {s}, not a `Fin`"
        | _ => return ← refuse s!"sort {n} is {s}, not a `Fin`"
      | _ => return ← refuse s!"the CTI gives no size for sort {n}"
    let sortsText := "{ " ++ ", ".intercalate sorts.toList ++ " }"
    let theoryText ← match ctiTheory mod (cti.getObjValD "theory") with
      | .ok text => pure text
      | .error e => return ← refuse e
    let env ← getEnv
    let some inst := (Parser.runParserCategory env `term sortsText).toOption
      | return ← refuse "the sorts do not parse"
    let some th := (Parser.runParserCategory env `term theoryText).toOption
      | return ← refuse "the theory does not parse"
    withModelInstance ⟨inst⟩ ⟨th⟩ fun ns => do
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let fn ← `(fun (pre label : Json) (deadline : Nat) =>
        let _ : Display $(q `State) := $(q `stateDisplay)
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        let _ : Hashable $(q `State) := $(q `stateHash)
        Replay.reachCti $(q `model) (fun st => ($(q `viewDisplay)).display ($(q `toView) st)) pre label deadline)
      let reach ← liftTermElabM <| evalCti fn
      let found ← reach (cti.getObjValD "preState") (cti.getObjValD "label") ((← IO.monoMsNow) + ms.getNat)
      IO.println (found.setObjVal! "instance" (Json.mkObj [("sorts", toJson sortsText),
        ("theory", toJson theoryText)])).compress

end Veil.ModelChecker.Refinement
