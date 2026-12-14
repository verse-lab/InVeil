import VeilRefinement.Symbolic
import VeilRefinement.RelyGuarantee.Core

/-! Diagnostic symbolic queries. Outcomes here are deliberately not certificates. -/
namespace InVeil.RelyGuarantee
open Lean Elab Command Term Meta Veil
open Veil.ModelChecker.Refinement.Symbolic

syntax (name := rgQuery)
  "#rg_query " ident ident (" depth " num)? " by " tacticSeq : command

@[command_elab rgQuery] def elabRgQuery : CommandElab := fun stx => do
  let obligation ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let subject ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let stmt ← liftTermElabM do
    let c ← mkConstWithFreshMVarLevels subject
    let prop ← forallTelescopeReducing (← inferType c) fun args _ => do
      let value := mkAppN c args
      let queryArgs := if stx[3].isNone then #[value] else #[value, mkNatLit (stx[3][1].isNatLit?.getD 0)]
      let goal ← mkAppM obligation queryArgs
      mkForallFVars args goal
    PrettyPrinter.delab (← instantiateMVars prop)
  -- A diagnostic query's failed proof emits Lean errors on SAT/unknown. Its structured
  -- outcome is the diagnostic; do not let those messages turn it into a compilation error.
  let messages := (← get).messages
  let (outcome, model, elapsed, solver) ← runQuery stmt ⟨stx[5]⟩ `inveil_rg_query
    (veil.smt.timeout.get (← getOptions)) fun model => do
      let values ← model.ctx.runMetaM <| model.values.mapM fun (key, value) => do
        return Json.mkObj [("term", toJson (toString (← ppExpr key))),
          ("value", toJson (toString (← ppExpr value)))]
      return toJson values
  modify fun state => { state with messages }
  logInfo <| Json.compress <| Json.mkObj [
    ("status", toJson outcome.status), ("diagnostic_only", toJson true),
    ("elapsed_ms", toJson elapsed), ("solver_ms", toJson solver),
    ("counterexample", model.getD Json.null),
    ("detail", toJson (match outcome with | .unknown s | .error s => s | _ => ""))]

end InVeil.RelyGuarantee
