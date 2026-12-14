import VeilChain.Step

namespace VeilChain
open Lean Meta Elab Command
open Veil

/-- No execution from this theory and state can raise any exception. -/
def NoThrowAt {m : Mode} {ρ σ α : Type} (act : VeilM m ρ σ α) (th : ρ) (s : σ) : Prop :=
  ∀ ex, act.doesNotThrow_ex (fun t x => t = th ∧ x = s) ex

theorem noThrowAt_of_vc {m : Mode} {ρ σ α : Type} {act : VeilM m ρ σ α}
    {assu : ρ → Prop} {inv : ρ → σ → Prop} {th : ρ} {s : σ}
    (vc : ∀ ex, act.doesNotThrowAssuming_ex assu inv ex)
    (ha : assu th) (hi : inv th s) : NoThrowAt act th s := by
  intro ex t x h
  obtain ⟨rfl, rfl⟩ := h
  exact vc ex t x ⟨ha, hi⟩

end VeilChain

namespace VeilChain
open Lean Meta Elab Command

/-- Prove each original action's VC with proof reconstruction, then bundle them
as a predicate on one state and a theorem deriving it from the model invariant.
Only the action arguments and exception identifier vary between the VCs. -/
elab "#gen_no_throw_theorem " model:ident : command => do
  let m := model.getId
  let predName := m ++ `NoThrow
  let acts ← liftTermElabM <| Step.labels m
  let some (first, arity) := acts[0]? | throwError "model has no actions"
  elabCommand (← `(#chain_no_throw $(mkIdent predName) : $model))
  liftTermElabM do
    let firstType := (← getConstInfo (predName ++ first)).type
    forallTelescope firstType fun args goal => do
      let params := args.take (args.size - arity - 1)
      let_expr Veil.VeilM.doesNotThrowAssuming_ex _ ρ σ _ _ assu inv _ := goal
        | throwError "unexpected no-throw VC for {first}"
      withLocalDeclD `th ρ fun th => withLocalDeclD `s σ fun s =>
        withLocalDeclD `ha (mkApp assu th) fun ha =>
        withLocalDeclD `hi (mkApp2 inv th s) fun hi => do
          let mut statements := #[]
          let mut proofs := #[]
          for (a, n) in acts do
            let vc := mkAppN (mkConst (predName ++ a)) params
            let (statement, proof) ← forallBoundedTelescope (← inferType vc) n fun ps _ => do
              let applied := mkAppN vc ps
              let proof ← mkAppM ``noThrowAt_of_vc #[applied, ha, hi]
              return (← mkForallFVars ps (← inferType proof), ← mkLambdaFVars ps proof)
            statements := statements.push statement
            proofs := proofs.push proof
          let mut body := statements.back!
          let mut value := proofs.back!
          for i in [:acts.size - 1] do
            let j := acts.size - 2 - i
            value := mkApp4 (mkConst ``And.intro) statements[j]! body proofs[j]! value
            body := mkApp2 (mkConst ``And) statements[j]! body
          -- Infer model parameters from the theory and state in NoThrow th s.
          let lctx := params.foldl (init := ← getLCtx) fun ctx p =>
            if (ctx.get! p.fvarId!).binderInfo.isExplicit then
              ctx.setBinderInfo p.fvarId! .implicit
            else ctx
          withLCtx lctx (← getLocalInstances) do
            let inputs := params ++ #[th, s]
            let pred ← mkLambdaFVars inputs body
            let ty ← mkForallFVars inputs (mkSort .zero)
            addDecl (.defnDecl (mkDefinitionValEx predName [] ty pred (.regular 1) .safe []))
            let name := m ++ `noThrow_of_invariants
            let xs := inputs ++ #[ha, hi]
            let result ← mkForallFVars xs (mkAppN (mkConst predName) inputs)
            addDecl (.thmDecl (mkTheoremValEx name [] result (← mkLambdaFVars xs value) []))

end VeilChain
