import VeilChain.Compose
import VeilRefinement.Symbolic

/-! The unbounded benchmark goal for a fixed functional refinement map. -/
namespace Veil.ModelChecker.Refinement
open Lean Elab Command Symbolic

syntax (name := refinementGoal) "#refinement_goal " ident " : " ident " => " ident : command

/-- Instantiate the assembled invariant on the same theory and abstract state
representation that the symbolic transition system uses. -/
private def baselineInvariantAt (ctx : Ctx) (th s : Ident) : CommandElabM Term := do
  let name := assembledInvariantsName
  let (parameters, _) ← ctx.C.declarationAllParams name
    ctx.C._derivedDefinitions[name]!.declarationKind
  let sorts := ctx.cSorts
  let args ← parameters.mapM fun parameter => do
    if parameter.name == fieldRepresentationName then
      `($(mkIdent (ctx.C.name ++ instAbstractFieldRepresentationName)) $sorts*)
    else if parameter.name == lawfulFieldRepresentationName then
      `($(mkIdent (ctx.C.name ++ instLawfulAbstractFieldRepresentationName)) $sorts*)
    else
      match parameter.kind with
      | .backgroundTheory => pure ctx.cTheoryT
      | .environmentState => pure ctx.cStateT
      | .fieldConcreteType => `(@$(mkIdent (ctx.C.name ++ fieldAbstractDispatcherName)) $sorts*)
      | .moduleTypeclass _ | .definitionParameter _ .typeclass => `(_)
      | _ => pure ⟨mkIdent parameter.name⟩
  `(@$(mkIdent (ctx.C.name ++ name)) $args* $th $s)

@[command_elab refinementGoal]
def elabRefinementGoal : CommandElab := fun stx => do
  let `(command| #refinement_goal $name:ident : $c:ident => $a:ident) := stx | throwUnsupportedSyntax
  elabCommand (← `(command| open Classical in
    symbolic_refinement $name : $c => $a { state_map using $name }))
  let some spec := findSpec? (← getEnv) ((← getCurrNamespace) ++ name.getId)
    | throwErrorAt name "missing symbolic refinement"
  let ctx ← mkCtx spec
  let binders := ctx.binders
  let concrete ← `($(mkIdent (ctx.C.name ++ `relationalTransitionSystem)) $(ctx.cSorts)*)
  let abstractSys ← `($(mkIdent (ctx.A.name ++ `relationalTransitionSystem)) $(ctx.aArgs)*)
  let simulation ← `(VeilChain.Simulation $concrete $abstractSys
    ($(mkIdent spec.theoryMapFn) $(ctx.mapArgs)*) ($(mkIdent spec.stateMapFn) $(ctx.mapArgs)*)
    ($concrete).reachable)
  let statement ← if binders.isEmpty then pure simulation else `(∀ $binders*, $simulation)
  let (th, s) := (mkIdent `th, mkIdent `s)
  let inv ← baselineInvariantAt ctx th s
  let reachableInv ← `(∀ ($th : $(ctx.cTheoryT)) ($s : $(ctx.cStateT)),
    ($concrete).reachable $th $s → $inv)
  let baseline ← if binders.isEmpty then pure reachableInv else `(∀ $binders*, $reachableInv)
  let obligation := mkIdent (name.getId ++ `Obligation)
  let baselineInvariant := mkIdent (name.getId ++ `BaselineInvariant)
  elabCommand (← `(command| open Classical in
    def $obligation : Prop := $statement))
  elabCommand (← `(command| open Classical in
    def $baselineInvariant : Prop := $baseline))
  -- The checker audits the conditional proof and independently replays the
  -- baseline invariant certificate on the same protected inputs.
  elabCommand (← `(command|
    def $(mkIdent (name.getId ++ `ProofObligation)) : Prop := $baselineInvariant → $obligation))

end Veil.ModelChecker.Refinement
