import VeilChain.Step

/-! A theorem named `Action.pathN.clause` proves the corresponding prepared
coupling goal. Use `chain.relativeProofNames` when checking the coupling set.
The string form of the attribute continues to handle unprepared goals. -/

namespace VeilChain.Sim
open Lean Meta Elab Tactic

syntax (name := chainLeafByName) "chain_leaf" (" (" "by " tacticSeq ")")? : attr

private def leafKey (decl : Name) : Except String String := do
  if let .str (.str _ part) clause := decl then
    if part == "property" || part == "assumptions" then return s!"{part}/{clause}"
  let .str (.str (.str _ act) path) clause := decl
    | throw "expected Action.pathN.clause"
  let some index := (path.drop 4).toString.toNat?
    | throw "expected a path number in Action.pathN.clause"
  unless path == s!"path{index}" do throw "expected Action.pathN.clause"
  return s!"{act}/{index}/{clause}"

/-- Supply precisely the local context from which the theorem was generated. -/
elab "apply_prepared_leaf " id:ident : tactic => withMainContext do
  let decl := id.getId
  if ← sorried (← getEnv) decl then throwError "incomplete leaf theorem {decl}"
  let goal ← getMainGoal
  let args := (← getLCtx).foldl (init := #[]) fun xs d =>
    if d.isImplementationDetail then xs else xs.push d.toExpr
  let proof := mkAppN (← mkConstWithFreshMVarLevels decl) args
  check proof
  unless ← isDefEq (← inferType proof) (← goal.getType) do
    throwError "theorem {decl} does not prove the prepared goal"
  goal.assign proof
  replaceMainGoal []

initialize
  registerBuiltinAttribute {
    name := `chainLeafByName
    descr := "match a coupling theorem by its action, path and clause"
    add := fun decl stx _ => do
      let .thm := (← getAsyncConstInfo decl).kind
        | throwErrorAt stx "expected a theorem"
      let .ok key := leafKey decl
        | throwErrorAt stx "expected a theorem named Action.pathN.clause"
      let prep : TSyntax `Lean.Parser.Tactic.tacticSeq ←
        if stx[1].isNone then `(tacticSeq| chain_prepare) else pure ⟨stx[1][2]⟩
      let proof ← `(tacticSeq| ($prep:tacticSeq); apply_prepared_leaf $(mkIdent decl))
      modifyEnv (leafTactics.addEntry · (key, proof.raw)) }

end VeilChain.Sim

/-- Prove the named clauses together by induction over reachable states. -/
syntax (name := checkChainInvariant) "#check_chain_invariant " ident " : " ident " [" ident,* "]"
  (&" after " "[" ident,* "]")? : command

@[command_elab checkChainInvariant]
def elabCheckChainInvariant : Lean.Elab.Command.CommandElab :=
  VeilChain.Step.elabChainInvariant
