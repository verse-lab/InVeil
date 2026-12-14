import Veil

/-! # Assumptions a proof established for one theory

`#model_check` evaluates every assumption of a module on the instance's theory
before it searches, so each must be decidable. A finite instance
(`FiniteInst.lean`, the problem with its sorts instantiated) keeps the
problem's assumptions: laws quantified over its infinite carriers (every
integer, every list, every record), which no procedure decides. That the
instance's theory satisfies them is a theorem, not a search.

`#assumptions_hold_for th by tac`, inside a module after `#gen_spec`, proves
with `tac` that the theory `th` (a constant of the module's `Theory`, on the
instance `{}`: a module whose sorts are its own types and enums) satisfies the module's assumptions,
as `#model_check … assumptions_hold_by tac` does (`Assumptions` unfolded
first), as a theorem whose axioms are audited (`witnessAxioms`: no `sorry`),
and records it (`witnessedTheories`). A search whose theory is `th`
(definitionally: `witnessedTheory?`) then does not evaluate them: a validation
profile's `#model_check` (`#harness_finite_fields in`) and executable
instances for walks, replays and `#safety_search`. Every other theory's
assumptions are evaluated as before. The kernel checks the proof: nothing is
taken on trust. -/

namespace Veil.ModelChecker.Refinement
open Lean Elab Command Term Meta

/-- `(module, theory)`: the module's assumptions hold for the theory constant
(`#assumptions_hold_for`). -/
initialize witnessedTheories : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- `#assumptions_hold_for th by tac`: `tac` proves the module's `Assumptions`
of the theory constant `th`; searches on `th` then skip evaluating them. -/
syntax (name := assumptionsHoldFor) "#assumptions_hold_for " ident " by " tacticSeq : command

/-- The axioms a witness may depend on: what the proof audit admits. -/
def witnessAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

@[command_elab assumptionsHoldFor]
def elabAssumptionsHoldFor : CommandElab := fun stx => do
  let mod ← Veil.getCurrentModule (errMsg := "#assumptions_hold_for: outside a Veil module")
  mod.throwIfSpecNotFinalized
  let th : Ident := ⟨stx[1]⟩
  let tac : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[3]⟩
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo th
  -- As `Veil.checkTheorySatisfiesAssumptions` (`#model_check … assumptions_hold_by`), on the
  -- instance `{}`, but a theorem: its axioms are audited, so a `sorry` records nothing.
  let thm := mod.name ++ Name.mkSimple ("inveil_assumptions_hold_" ++ "_".intercalate (name.components.map toString))
  let inst := mkIdent `inst
  let thv := mkIdent `th
  let sortArgs ← (← mod.uninterpretedParamIdents).mapM fun p => `($inst.$p:ident)
  let userTac ← `(tactic| ($tac:tacticSeq))
  Veil.elabVeilCommand (← `(command|
    set_option Elab.async false in
    theorem $(mkIdent (`_root_ ++ thm)) :
        (let $inst : $Veil.instantiationType := __veil_instantiation% {}
         let $thv : $Veil.theoryIdent $sortArgs* := $th
         $Veil.assembledAssumptions ($(mkIdent `ρ) := $Veil.theoryIdent $sortArgs*) $sortArgs* $thv) := by
      dsimp only [$Veil.assembledAssumptions:ident]
      $userTac:tactic))
  let axioms ← try liftCoreM (collectAxioms thm) catch _ => pure #[`missing]
  let bad := axioms.filter (!witnessAxioms.contains ·)
  unless bad.isEmpty do
    throwError "#assumptions_hold_for: the proof that {name} satisfies the assumptions of {mod.name} \
      depends on {bad.toList} (only {witnessAxioms} are admitted); not recorded"
  modifyEnv (witnessedTheories.addEntry · (mod.name, name))

/-- The theory constant of module `mod` whose assumptions a proof established
(`#assumptions_hold_for`) that `thy`, a search's theory argument, is
definitionally, if any. -/
def witnessedTheory? (mod : Name) (thy : Term) : TermElabM (Option Name) := do
  for (m, name) in witnessedTheories.getState (← getEnv) do
    unless m == mod do continue
    let some info := (← getEnv).find? name | continue
    let same ← withoutModifyingState do
      try
        let e ← elabTermEnsuringType thy info.type
        synthesizeSyntheticMVarsNoPostponing
        isDefEq e (mkConst name)
      catch _ => pure false
    if same then return some name
  return none

/-- Evidence supplied by a Support file for the chosen concrete theory. -/
class ConfiguredAssumptions (p : Prop) : Prop where
  witness : p

/-- Look for a kernel-checked assumption witness for the actual sorts and
theory selected by a file-runner instance. A Support file can provide a
parametric `ConfiguredAssumptions (Assumptions … theory)` instance. -/
def hasConfiguredAssumptions (mod : Veil.Module) (instTerm thy : Term) : CommandElabM Bool := do
  if mod.assumptions.isEmpty then return false
  let sorts ← mod.uninterpretedParamIdents
  let inst := mkIdent `inst
  let th := mkIdent `th
  let args ← sorts.mapM fun sort => `($inst.$sort:ident)
  let proposition ← `(term| let $inst : $Veil.instantiationType := __veil_instantiation% $instTerm
                            let $th : $Veil.theoryIdent $args* := $thy
                            $Veil.assembledAssumptions ($(mkIdent `ρ) := $Veil.theoryIdent $args*) $args* $th)
  liftTermElabM <| withoutModifyingState do
    let proof ← try
        let p ← Term.elabTermEnsuringType proposition (mkSort .zero)
        synthesizeSyntheticMVarsNoPostponing
        let some fact ← Meta.synthInstance? (← Meta.mkAppM ``ConfiguredAssumptions #[← instantiateMVars p])
          | return false
        instantiateMVars fact
      catch _ => return false
    if proof.hasMVar then return false
    for name in proof.getUsedConstants do
      let bad := (← collectAxioms name).filter (!witnessAxioms.contains ·)
      unless bad.isEmpty do
        throwError "configured Assumptions proof depends on unsupported axioms: {bad.toList}"
    return true

/-- Run `k` with the current module's assumptions set aside: what a search on a
witnessed theory (`witnessedTheory?`) elaborates, so that it evaluates none. -/
def withoutAssumptions (k : CommandElabM α) : CommandElabM α := do
  let mod ← Veil.getCurrentModule
  Veil.localEnv.modifyModule fun _ => { mod with assertions := mod.assertions.filter (·.kind != .assumption) }
  try k finally Veil.localEnv.modifyModule fun _ => mod

end Veil.ModelChecker.Refinement
