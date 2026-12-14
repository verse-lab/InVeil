import VeilRefinement.Frontend
import VeilRefinement.TracePattern

namespace Veil.ModelChecker.Refinement.GuidedWalk
open Lean Elab Command Veil

private structure ActionSpec where
  «action» : String
  args : Json := .null
  deriving FromJson

private structure StageSpec where
  «action» : String
  args : Json := .null
  within : Option Nat := none
  «without» : Option (Array ActionSpec) := none
  before : Option String := none
  after : Option String := none
  deriving FromJson

private structure Input where
  stages : Array StageSpec
  goal : Option String := none
  goalWithin : Option Nat := none
  bfsDepth : Option Nat := none
  bfsNodes : Option Nat := none
  bfsStall : Option Nat := none
  deriving FromJson

private inductive Argument where
  | bind (name : String)
  | literal (value : Term)
  deriving Inhabited

private structure ActionPattern where
  ctor : Ident
  args : Array (String × Option Argument)
  deriving Inhabited

private def actionPattern (mod : Module) (spec : ActionSpec) : CommandElabM ActionPattern := do
  let name := spec.«action».toName
  let some actionSpec := mod.actions.find? (·.name == name) |
    throwError "Unknown action '{spec.«action»}'"
  let fields ← match spec.args with
    | .null => pure []
    | .obj fields => pure fields.toList
    | _ => throwError "Arguments of '{name}' must be a JSON object"
  for (paramName, _) in fields do
    unless actionSpec.params.any (·.name.toString == paramName) do
      throwError "Unknown parameter '{paramName}' of action '{name}'"
  let args ← actionSpec.params.mapM fun p => do
    let key := p.name.toString
    let value := (fields.lookup key).getD .null
    let arg ← match value with
      | .null => pure none
      | .str text =>
        if text.startsWith "$" then
          if text == "$" then throwError "Empty variable name in action '{name}'"
          else pure (some (.bind text))
        else pure (some (.literal (quote text)))
      | .num _ | .bool _ => do
        let raw ← ofExcept (Parser.runParserCategory (← getEnv) `term value.compress)
        pure (some (.literal ⟨raw⟩))
      | _ => throwError "Argument '{key}' of '{name}' needs a scalar, a variable, or null"
    return (key, arg)
  return { ctor := mkIdent (`_root_ ++ mod.name ++ `Label ++ name), args }

private def matchesLabel (prior : Array ActionPattern) (current : ActionPattern)
    (bindNew : Bool) : CommandElabM Term := do
  -- Cursor labels have already matched their stages. Only a variable in the
  -- current pattern needs to inspect those labels.
  let bindsVariable := current.args.any fun (_, arg) => match arg with
    | some (.bind _) => true
    | _ => false
  let prior := if bindsVariable then prior else #[]
  let mut vars : Std.HashMap String Ident := {}
  let mut patterns : Array Term := #[]
  let mut equalities : Array Term := #[]
  for (pat, i) in (prior.push current).toList.zipIdx do
    let mut parts : Array Term := #[]
    for (_, arg) in pat.args do
      let part ← match arg with
        | none => `(_)
        | some (.bind name) => do
          let id ← liftMacroM <| MonadQuotation.withFreshMacroScope do
            return mkIdent (← MonadQuotation.addMacroScope `arg)
          if let some old := vars[name]? then
            equalities := equalities.push (← `($id = $old))
          else
            unless bindNew || i < prior.size do
              throwError "Forbidden event refers to unbound variable '{name}'"
            vars := vars.insert name id
          pure ⟨id⟩
        | some (.literal value) => do
          let id ← liftMacroM <| MonadQuotation.withFreshMacroScope do
            return mkIdent (← MonadQuotation.addMacroScope `arg)
          equalities := equalities.push (← `($id = $value))
          pure ⟨id⟩
      parts := parts.push part
    let ctor := Syntax.mkApp pat.ctor parts
    patterns := patterns.push (← `(some $ctor))
  let mut tests ← `(True)
  for eq in equalities.reverse do tests ← `($eq ∧ $tests)
  let previous := mkIdent `previous
  let label := mkIdent `label
  let inputs ← (List.range prior.size).toArray.mapM fun i =>
    `(Lean.Parser.Term.matchDiscr| $previous[$(quote i)]?)
  let inputs := inputs.push (← `(Lean.Parser.Term.matchDiscr| some $label))
  let wildcards := Array.replicate inputs.size (← `(_))
  let success ← `(Lean.Parser.Term.matchAltExpr| | $[$patterns],* => decide $tests)
  let failure ← `(Lean.Parser.Term.matchAltExpr| | $[$wildcards],* => false)
  let alternatives : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[⟨success.raw⟩, ⟨failure.raw⟩]
  `(fun $previous $label => match $[$inputs],* with $alternatives:matchAlt*)

private def predicate (mod : Module) (name : Option String) : CommandElabM Term :=
  match name with
  | none => `(fun _ _ => true)
  | some n => do
    let id := mkIdent (`_root_ ++ mod.name ++ n.toName)
    `(fun th st => decide ($id th st))

private def compilePattern (mod : Module) (ns : Name) (input : Input) : CommandElabM Term := do
  let q := fun n => mkIdent (`_root_ ++ ns ++ n)
  if input.stages.isEmpty then throwError "A guided walk needs at least one stage"
  let bfsDepth := input.bfsDepth.getD 4
  let bfsNodes := input.bfsNodes.getD 128
  if bfsDepth != 0 && bfsNodes == 0 then throwError "bfsNodes must be positive when BFS is enabled"
  let mut previous : Array ActionPattern := #[]
  let mut stages : Array Term := #[]
  for stage in input.stages do
    let excluded := stage.«without».getD #[]
    if previous.isEmpty && (stage.within.isSome || !excluded.isEmpty) then
      throwError "The first stage has no preceding gap for 'within' or 'without'"
    if stage.within == some 0 then throwError "'within' must be at least one step"
    let pattern ← actionPattern mod { «action» := stage.«action», args := stage.args }
    let accepts ← matchesLabel previous pattern true
    let excluded ← excluded.mapM fun a => do matchesLabel previous (← actionPattern mod a) false
    let prev := mkIdent `prev
    let label := mkIdent `label
    let mut banned ← `(false)
    for matcher in excluded.reverse do
      banned ← `(($matcher) $prev $label || $banned)
    let forbidden ← `(fun $prev $label => $banned)
    let before ← predicate mod stage.before
    let after ← predicate mod stage.after
    let captures := pattern.args.filterMap fun (p, a) => match a with
      | some (.bind name) => some (name, p)
      | _ => none
    stages := stages.push (← `({
      actionName := $(quote stage.«action»), accepts := $accepts,
      forbidden := $forbidden,
      before := $before, after := $after, within := $(quote stage.within), captures := $(quote captures)
      : TracePattern.Stage $(q `Theory) $(q `State) $(q `Label) }))
    previous := previous.push pattern
  let goal ← match input.goal with
    | none => `(none)
    | some g => do
      let name := g.toName
      unless mod.invariants.any (·.name == name) do throwError "Unknown invariant '{name}'"
      let id := mkIdent (`_root_ ++ mod.name ++ name)
      `(some (SafetyProperty.mk (name := $(quote name)) (property := fun th st => $id th st)))
  `({ stages := #[$stages,*], goal := $goal, goalWithin := $(quote (input.goalWithin.getD 0)),
      bfsDepth := $(quote bfsDepth), bfsNodes := $(quote bfsNodes),
      bfsStall := $(quote (input.bfsStall.getD 8))
    : TracePattern.Options $(q `Theory) $(q `State) $(q `Label) })

/-- Budgets and seed of the directed search. -/
structure Limits where
  numTraces : Nat := 0
  maxSteps : Nat := 100
  timeLimit : Nat := 60
  seed : Nat := 0

declare_command_config_elab elabLimits Limits

/-- Search the current module on the given types and theory for an action
subsequence specified by a JSON file. A pattern may name a final invariant to
falsify. Prefer an exact executable instance, with the usual window fallback. -/
syntax "#guided_walk " term:max term:max str Parser.Tactic.optConfig : command
syntax "#guided_walk " term:max str Parser.Tactic.optConfig : command

macro_rules
  | `(#guided_walk $instTerm:term $path:str $cfg:optConfig) =>
    `(#guided_walk $instTerm {} $path $cfg)

elab_rules : command
  | `(#guided_walk $instTerm:term $thTerm:term $path:str $cfg:optConfig) => do
    let current ← getCurrentModule
    let mod := (findExportedModule? (← getEnv) current.name).getD current
    let limits ← elabLimits cfg
    let input : Input ← ofExcept (fromJson? (← readJson path.getString))
    withModelInstance instTerm thTerm (preferExact := true) fun ns => do
      let pattern ← compilePattern mod ns input
      let id := mkIdent (`_root_ ++ ns ++ `guidedWalk)
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let equal ← if (← liftTermElabM (closureFields mod)).isEmpty then
          `(some (fun a b => (a : $(q `State)) == b))
        else `(none)
      let check ← `(def $id (cfg : Config) (exec : Execution) : IO Json :=
        let _ : Hashable $(q `State) := $(q `stateHash)
        let _ : Display $(q `State) := $(q `stateDisplay)
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        TracePattern.run $pattern $(q `model) $equal cfg exec)
      if refinement.requireExact.get (← getOptions) then
        -- Pattern predicates can use instances that the model itself does not use.
        withScope (fun scope => { scope with opts := scope.opts.set `Elab.async false }) do
          elabCommand check
        let axioms ← liftCoreM <| collectAxioms (ns ++ `guidedWalk)
        if axioms.contains Window.preludeAxiom then
          throwError "The guided pattern for {mod.name} uses windowed enumeration"
      else
        elabCommand check
      let config ← `({
        mode := .simulate, stallSteps := 0, numTraces := $(quote limits.numTraces),
        maxSteps := $(quote limits.maxSteps), timeLimit := $(quote limits.timeLimit),
        seed := $(quote limits.seed) : Config })
      withScope (fun scope => { scope with opts := scope.opts.set `refinement.coverageStallMs (0 : Nat) }) do
        Native.elabCheck id config

end Veil.ModelChecker.Refinement.GuidedWalk
