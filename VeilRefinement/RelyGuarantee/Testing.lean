import VeilRefinement.Frontend
import VeilRefinement.RelyGuarantee.Veil

/-! Test a decomposition's state exports and step guarantees on real executions
of the protected model: `#rg_walk` runs the refinement checks' random walks
(`Veil.ModelChecker.Refinement.simulate`) on one finite instance of it.

The walks take the model's own executable transitions, so nothing lists states
or actions. On every state visited, each component's `exported` is read on its
view of that state. On every step out of a visited state, taken or not, the
`guarantee` of the component that owns the step's label is read on its views
of the two states. Neither filters a state or a step. A violation ends the run
with the trace and the seed.

A check is evaluated by compiled code: `decide` of the proposition, with a
`Decidable` instance found on the instance's finite sorts (`decideTerm`). A
check Lean cannot decide, or cannot compile, is reported and left unread. -/

namespace InVeil.RelyGuarantee
open Lean Elab Command Term Meta
open Veil.ModelChecker Veil.ModelChecker.Concrete Veil.ModelChecker.Refinement

/-- Random walks of `c`: `exports` name the checks read on every state visited,
`guarantees` those read on every step out of one whose label `owner` gives
their component. The walks are `simulate`'s, against an abstract model with one
state that every step leaves unchanged, so the refinement obligation is empty.
At most `traces` walks of `steps` steps, until `deadline` (an `IO.monoMsNow`). -/
def walk {ρ σ κ : Type} [Hashable σ] [Veil.Display ρ] [Veil.Display σ] [Veil.Display κ] (c : Model ρ σ κ)
    (exports : List (Name × (σ → Bool))) (owner : κ → Nat)
    (guarantees : List (Nat × Name × (σ → σ → Bool))) (seed traces steps deadline : Nat) : IO Json := do
  let unmet := c.params.violatedAssumptions c.th
  unless unmet.isEmpty do
    return Json.mkObj [("result", "instance_violates_assumptions"), ("assumptions", toJson unmet)]
  let invariants := exports.map fun (name, holds) =>
    ({ name, property := fun _ s => holds s = true } : SafetyProperty ρ σ)
  let nothing : Model Unit Unit Unit := {
    th := (), system := { initStates := [()], tr := fun _ _ => ⟨[], []⟩ }
    pickSource := { initStates := [((), [])], tr := fun _ => ⟨[], []⟩ }
    params := { invariants := [], earlyTerminationConditions := [] }
    kind := fun _ => .anonymous, names := [], description := "" }
  let edge := fun pre label post => guarantees.filterMap fun (component, name, holds) =>
    if owner label == component && !holds pre post then some name else none
  let (id, cancel) ← allocProgressInstance (.simulation {})
  let cfg : Refinement.Config := { mode := .simulate, seed, numTraces := traces, maxSteps := steps, timeLimit := 0 }
  let found ← simulate { c with params := { c.params with invariants } } nothing (fun _ => ()) (fun _ _ => true)
    cfg id cancel (deadline := some deadline) (edge := some edge)
  finishProgress id found
  return found

/-- A `Decidable` instance of `p`, or an error naming the proposition Lean has
none for. Where Lean finds none for `p` itself: an equality of functions is
decided pointwise, one of structures field by field; a connective or a
quantifier from the instances of its parts; a `match` case by case; a
definition is unfolded. So a quantifier is decided where Lean enumerates its
domain, a finite sort of the instance, and an instance written beside a
definition is used before the definition is unfolded. -/
partial def decideTerm (p : Expr) : MetaM Expr := do
  let p ← instantiateMVars p
  let goal := mkApp (mkConst ``Decidable) p
  let synth : MetaM (Option Expr) := try synthInstance? goal catch _ => pure none
  if let some found ← synth then return found
  if let some (type, a, b) := p.eq? then
    let type ← whnf type
    if let .forallE name domain _ info := type then
      let pointwise ← withLocalDecl name info domain fun x => do
        mkForallFVars #[x] (← mkEq (mkApp a x).headBeta (mkApp b x).headBeta)
      return ← mkAppOptM ``decidable_of_iff
        #[p, pointwise, ← mkAppM ``Iff.symm #[← mkAppOptM ``funext_iff #[none, none, a, b]], ← decideTerm pointwise]
    if let .const name levels := type.getAppFn then
      if isStructure (← getEnv) name then
        let fields := getStructureFields (← getEnv) name
        let «of» := fun (x : Expr) => fields.mapM fun field => mkProjection x field
        let split := mkAppN (.const ((getStructureCtor (← getEnv) name).name ++ `injEq) levels)
          (type.getAppArgs ++ (← «of» a) ++ (← «of» b))
        let some (_, _, parts) := (← inferType split).eq? | throwError "no Decidable instance for {p}"
        return ← mkExpectedTypeHint
          (← mkAppOptM ``decidable_of_decidable_of_eq #[parts, none, ← decideTerm parts, ← mkEqSymm split]) goal
  let reduced ← whnfCore p
  if reduced != p then return ← decideTerm reduced
  -- A `match` on a variable: the same match, each case its own instance.
  if let some app ← matchMatcherApp? p then
    if app.remaining.isEmpty then
      let motive ← lambdaTelescope app.motive fun xs _ =>
        mkLambdaFVars xs (mkApp (mkConst ``Decidable) { app with discrs := xs }.toExpr)
      let alts ← app.alts.mapM fun alt => lambdaTelescope alt fun xs body => do
        mkLambdaFVars xs (← decideTerm body)
      return { app with motive, alts }.toExpr
  -- The parts: an implication's two sides, a ∀'s body, the propositions and predicates an application takes.
  let parts ← match p with
    | .forallE name domain body info =>
      if (← isProp domain) && !body.hasLooseBVars then pure #[domain, body] else
        pure #[← withLocalDecl name info domain fun x => mkLambdaFVars #[x] (body.instantiate1 x)]
    | _ => p.getAppArgs.filterM fun arg => lambdaTelescope arg fun _ body => isProp body
  unless parts.isEmpty do
    -- Each part's instance, a local instance while Lean looks again.
    let instances ← parts.mapM fun part => lambdaTelescope part fun xs body => do
      mkLambdaFVars xs (← decideTerm body)
    -- As the part is written: an instance found by unfolding it is of the unfolded proposition.
    let types ← parts.mapM fun part => lambdaTelescope part fun xs body => do
      mkForallFVars xs (mkApp (mkConst ``Decidable) body)
    let found ← withLocalDeclsD (types.mapIdx fun i type => ((`part).appendIndexAfter i, fun _ => pure type)) fun hs => do
      let some found ← synth | return none
      return some ((← mkLambdaFVars hs found).beta instances)
    if let some found := found then return found
  match ← unfoldDefinition? p with
  | some unfolded => decideTerm unfolded
  | none => throwError "no Decidable instance for {p}"

/-- Declare and compile `name := value`, at once: a definition that does not
compile (it depends on a `noncomputable` one) is an error here, not a later message. -/
private def compile (name : Name) (value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  withOptions (Elab.async.set · false) <| addAndCompile <| .defnDecl {
    name, levelParams := [], type := (← inferType value), value := value, hints := .abbrev, safety := .safe }

/-- `plan` at `inst`, an instance of the protected model: its
parameters as that model's `system` at the instance's sorts and theory fixes
them. The plan must decompose that system. -/
private def planAt (plan system inst : Name) : MetaM Expr := do
  let fill := fun (args : Array Expr) => args.forM fun arg => do
    unless ← arg.mvarId!.isAssigned do
      if let some found ← (try synthInstance? (← inferType arg) catch _ => pure none) then arg.mvarId!.assign found
  let target ← mkConstWithFreshMVarLevels system
  let (targetArgs, _, _) ← forallMetaTelescopeReducing (← inferType target)
  unless ← isDefEq targetArgs.back! (mkConst (inst ++ `theory)) do
    throwError "the instance's theory is not a theory of the protected model"
  fill targetArgs
  let value ← mkConstWithFreshMVarLevels plan
  let (args, _, type) ← forallMetaTelescopeReducing (← inferType value)
  let_expr Decomposition _ _ sys := ← whnf type | throwError "expected a Decomposition, got {type}"
  unless ← isDefEq sys (mkAppN target targetArgs) do
    throwError "the plan is not a decomposition of the protected model, whose executions a walk takes"
  fill args
  for arg in args do
    if (← instantiateMVars arg).hasExprMVar then
      throwError "cannot infer the plan's parameter of type {← inferType arg} at the walk's instance"
  instantiateMVars (mkAppN value args)

private structure WalkLimits where
  seed : Nat := 0
  numTraces : Nat := 10000
  maxSteps : Nat := 100
  deadline : Nat := 0

declare_command_config_elab elabWalkLimits WalkLimits

private def elabPlanWalk (plan system inst : Name) (names : Array String) (limits : WalkLimits) :
    CommandElabM Unit := do
  let aux := inst ++ `check
  let (exports, owner?, guarantees, unchecked) ← liftTermElabM do
    let d ← whnf (← planAt plan system inst)
    let_expr Decomposition.mk _ _ _ count component owner _ := d
      | throwError "the plan does not reduce to a decomposition"
    let some count := (← whnf count).rawNatLit? | throwError "component count must reduce to a numeral"
    unless count == names.size do throwError "manifest and plan have different component counts"
    let mut exports : Array (Name × Name) := #[]
    let mut guarantees : Array (Nat × Name × Name) := #[]
    let mut unchecked : Array Json := #[]
    let skipped := fun (check : Name) (why : Exception) => do
      return Json.mkObj [("check", toJson check), ("reason", ((← why.toMessageData.toString).take 2000).toString)]
    let mut owner? : Option Name := none
    try
      compile (aux ++ `owner) (← withLocalDeclD `label (mkConst (inst ++ `Label)) fun label => do
        mkLambdaFVars #[label] (← mkAppM ``Fin.val #[mkApp owner label]))
      owner? := some (aux ++ `owner)
    catch why => unchecked := unchecked.push (← skipped `owner why)
    for index in [:count] do
      let fin ← mkAppOptM ``Fin.mk #[some (mkNatLit count), some (mkNatLit index),
        some (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit index, mkNatLit count]))]
      let_expr Component.mk _ _ view _ _ _ _ _ _ exported guarantee := ← whnf (mkApp component fin)
        | throwError "component {index} does not reduce to a structure"
      -- `decide` of `prop` on the component's views of walked states, compiled as `name`; none for `True`.
      let read := fun (name : Name) (states : Array Name) (prop : Array Expr → Expr) => do
        let value ← withLocalDeclsD (states.map fun s => (s, fun _ => pure (mkConst (inst ++ `State)))) fun states => do
          let p := (prop (states.map fun s => mkApp view (mkApp (mkConst (inst ++ `toView)) s))).headBeta
          if p.isConstOf ``True then return none
          return some (← mkLambdaFVars states (← mkAppOptM ``Decidable.decide #[p, ← decideTerm p]))
        value.mapM fun value => do compile name value; pure name
      let check := names[index]!.toName ++ `exported
      try
        if let some name ← read (aux ++ check) #[`s] fun views => mkApp exported views[0]! then
          exports := exports.push (check, name)
      catch why => unchecked := unchecked.push (← skipped check why)
      let check := names[index]!.toName ++ `guarantee
      if owner?.isSome then
        try
          if let some name ← read (aux ++ check) #[`s, `t] fun views => mkApp2 guarantee views[0]! views[1]! then
            guarantees := guarantees.push (index, check, name)
        catch why => unchecked := unchecked.push (← skipped check why)
    return (exports, owner?, guarantees, unchecked)
  let checked := exports.map (·.1) ++ guarantees.map (·.2.1)
  let report := fun (found : Json) (status : String) (failure : Json) =>
    IO.println ([("status", toJson status), ("failure", failure), ("checked", toJson checked),
      ("unchecked", Json.arr unchecked)].foldl (fun j (k, v) => j.setObjVal! k v) found).compress
  if checked.isEmpty then
    return ← report (Json.mkObj []) "inconclusive" "no state export or step guarantee to read: see unchecked"
  let q := fun n => mkIdent (`_root_ ++ inst ++ n)
  let exportTerms ← exports.mapM fun (check, name) => `(($(quote check), $(mkIdent (`_root_ ++ name))))
  let guaranteeTerms ← guarantees.mapM fun (index, check, name) =>
    `(($(quote index), $(quote check), $(mkIdent (`_root_ ++ name))))
  let ownerTerm ← match owner? with
    | some name => `($(mkIdent (`_root_ ++ name)))
    | none => `(fun _ => 0)
  let fn ← `(fun (deadline : Nat) =>
    let _ : Hashable $(q `State) := $(q `stateHash)
    let _ : Veil.Display $(q `State) := $(q `stateDisplay)
    let _ : Veil.Display $(q `Theory) := $(q `theoryDisplay)
    let _ : Veil.Display $(q `Label) := $(q `labelDisplay)
    InVeil.RelyGuarantee.walk $(q `model) [$exportTerms,*] $ownerTerm [$guaranteeTerms,*]
      $(quote limits.seed) $(quote limits.numTraces) $(quote limits.maxSteps) deadline)
  let run ← liftTermElabM <| evalWalk fn
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  let budget := if limits.deadline == 0 then 60000 else limits.deadline - now
  let found ← run ((← IO.monoMsNow) + budget)
  let kind := (found.getObjValD "violation").getObjValD "kind"
  if found.getObjValD "result" == .str "found_violation" then
    if kind == .str "safety_failure" then report found "violation" "exported state guarantee"
    else if kind == .str "step_failure" then report found "violation" "step guarantee"
    else report found "inconclusive" "the model itself fails on this instance: see violation"
  else if found.getObjValD "result" == .str "no_violation_found" && found.getObjValD "steps" != toJson (0 : Nat) then
    report found "tested" .null
  else report found "inconclusive" "the walks took no step: see result"

/-- Walk the protected model on the given types and theory and read the plan's
state exports and step guarantees. Supply component names in the plan's order.
The deadline is Unix time in milliseconds. Prints one JSON line with the walks'
result, the checks read, and each check Lean could not evaluate with its reason. -/
syntax (name := rgWalk) "#rg_walk " ident " : " ident ppSpace term:max ppSpace term:max
  " [" str,* "]" Parser.Tactic.optConfig : command

@[command_elab rgWalk] def elabRgWalk : CommandElab := fun stx => do
  let `(#rg_walk $planId:ident : $moduleId:ident $instTerm:term $thTerm:term [$names:str,*] $cfg:optConfig) := stx
    | throwUnsupportedSyntax
  let plan ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo planId
  let some mod := findExportedModule? (← getEnv) moduleId.getId
    | throwErrorAt moduleId "No exported Veil module named '{moduleId.getId}'"
  let limits ← elabWalkLimits cfg
  let names := names.getElems.map (·.getString)
  let system ← liftCoreM <| mkFreshUserName `InVeilWalkSystem
  elabCommand (← `(command| #rg_system $(mkIdent system) : $moduleId))
  let system := (← getCurrNamespace) ++ system
  withModelInstance instTerm thTerm (module? := some mod) fun inst => do
    elabPlanWalk plan system inst names limits

end InVeil.RelyGuarantee
