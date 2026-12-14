import VeilHarness.Derive

open Lean Elab Command Veil

namespace InVeil.GivenInvariant

structure Reference where
  model : Name
  offset : Nat
  clauses : Array Expr
  deriving Inhabited

initialize reference : EnvExtension (Option Reference) ← registerEnvExtension (pure none)

private def inductiveBodies (offset : Nat) : CommandElabM (Array Expr) := do
  let mod ← getCurrentModule
  let ds := (derivationsExt.getState (← getEnv)).filter (·.veilModule == mod.name)
  let mut bodies := #[]
  for clause in mod.assertions[offset...*] do
    unless clause.kind matches .invariant do throwError "expected an invariant"
    if ds.any (·.target == clause.name) then continue
    let info ← getConstInfo (mod.name ++ clause.name)
    let some value := info.value? | throwError "missing clause body for {clause.name}"
    -- Veil gives the implicit theory/state binders autoParam defaults. Their
    -- tactic declarations carry the clause name; the binder type is the first argument.
    let normalized := value.replace fun e =>
      if e.isAppOfArity ``autoParam 2 then some e.getAppArgs[0]! else none
    bodies := bodies.push normalized
  return bodies

/-- Elaborate the supplied predicates in the model before candidate clauses and lemmas. -/
elab "#given_reference" clauses:assertionDeclaration* "#end_given" : command => do
  let mod ← getCurrentModule
  let bodies ← withoutModifyingEnv do
    for clause in clauses do elabCommand clause
    inductiveBodies mod.assertions.size
  modifyEnv fun env => reference.setState env (some ⟨mod.name, mod.assertions.size, bodies⟩)

/-- Compare the elaborated predicate bodies, independently of clause names and order.
Every model target needs a single-state derivation, so it adds no independent induction premise. -/
elab "#check_given_invariant" : command => do
  let some ref := reference.getState (← getEnv) | throwError "missing given invariant"
  let mod ← getCurrentModule
  unless mod.name == ref.model do throwError "the given model changed"
  let ds := (derivationsExt.getState (← getEnv)).filter (·.veilModule == mod.name)
  for a in mod.assertions[:ref.offset] do
    if a.kind matches .safety | .invariant then
      unless ds.any (·.target == a.name) do throwError "derive [{a.name}] from the given clauses"
  let found ← inductiveBodies ref.offset
  unless ref.clauses.size == found.size do throwError "the inductive clause count changed"
  let mut remaining := found.toList
  for body in ref.clauses do
    unless remaining.contains body do throwError "a given inductive clause was changed or removed"
    remaining := remaining.erase body

end InVeil.GivenInvariant
