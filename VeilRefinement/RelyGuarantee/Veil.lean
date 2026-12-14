import Veil
import VeilRefinement.RelyGuarantee.Core
import VeilRefinement.Symbolic

/-! The system of a Veil model, from its actual transition relation and safety clauses: what a
plan of a decomposition spec is a plan of (`Testing.lean`, `SMT.lean`). -/
namespace InVeil.RelyGuarantee
variable {Theory State Action : Type}
open Lean Elab Command Term Meta Veil
open Veil.ModelChecker.Refinement.Symbolic

def ofRTS (rts : Veil.RelationalTransitionSystem Theory State Action)
    (th : Theory) (property : State → Prop) : System State Action where
  assumptions := rts.assumptions th
  initial := rts.init th
  step := fun a s t => rts.tr th s a t
  «safety» := property

/-- Generate the system from the exported model's actual RTS and *all* safety
clauses. No agent-provided transition or safety expression is accepted here. -/
syntax (name := rgSystem) "#rg_system " ident " : " ident : command
@[command_elab rgSystem] def elabRgSystem : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let safeties := safetyNames ctx.C
  if safeties.isEmpty then throwError "the target model has no safety clauses"
  let th := mkIdent `rgTheory
  let s := mkIdent `rgState
  let clauses ← safeties.mapM fun clause =>
    clauseApp ctx.C (ctx.cSorts.map (⟨·⟩)) clause ctx.cTheoryT ctx.cStateT th s
  let property ← repeatedAnd clauses
  let binders := ctx.cBinders
  -- The RTS has instance binders (at least Inhabited for each sort). A bare
  -- @-application of only the sorts leaves those binders unapplied. Let Lean
  -- synthesize them from the generic binders retained by this declaration.
  let sorts := ctx.cSorts
  let rts ← `($(mkIdent (ctx.C.name ++ assembledRTSName)) $sorts*)
  let name : Ident := ⟨stx[1]⟩
  elabCommand (← `(command|
    noncomputable def $name $[$binders]* ($th : $(ctx.cTheoryT)) :=
      ofRTS $rts $th (fun ($s : $(ctx.cStateT)) => $property)))

/-- The disjunction of the actual owned actions' transition predicates, with their
parameters existentially quantified. Avoid quantifying over the action-label datatype:
its case eliminator is higher-order and would be dropped by the SMT translator. -/
syntax (name := rgSteps) "#rg_steps " ident &" of " ident " [" ident,* "]" : command
@[command_elab rgSteps] def elabRgSteps : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let th := mkIdent `th
  let s := mkIdent `s
  let t := mkIdent `t
  let mut steps : Array Term := #[]
  for label in stx[5].getSepArgs do
    let act := label.getId
    let pred := ctx.C.name ++ act ++ `ext ++ `wp_local_eq ++ `pred
    let params ← liftTermElabM <| forallTelescope (← getConstInfo pred).type fun args _ => do
      let sorts ← args.filterM fun a => do
        let ty ← inferType a
        return ty.isSort || (← isClass? ty).isSome
      (args.extract sorts.size (args.size - 4)).mapM fun p => do
        return (mkIdent (← p.fvarId!.getUserName), ← PrettyPrinter.delab (← inferType p))
    let names := params.map (·.1)
    let tr := mkIdent (ctx.C.name ++ toTransitionName (toExtName act))
    let mut step ← `($tr (ρ := $(ctx.cTheoryT)) (σ := $(ctx.cStateT))
      (χ := $(mkIdent (ctx.C.name ++ fieldAbstractDispatcherName)) $(ctx.cSorts)*) $(ctx.cSorts)* $names* $th $s $t)
    for (name, paramType) in params.reverse do
      step ← `(∃ $name:ident : $paramType, $step)
    steps := steps.push step
  let mut body ← `(False)
  if !steps.isEmpty then
    body := steps.back!
    for step in steps.pop.reverse do body ← `($step ∨ $body)
  let binders := ctx.cBinders
  let name : Ident := ⟨stx[1]⟩
  elabCommand (← `(command|
    def $name $[$binders]* ($th : $(ctx.cTheoryT)) ($s : $(ctx.cStateT)) ($t : $(ctx.cStateT)) : Prop := $body))

end InVeil.RelyGuarantee
