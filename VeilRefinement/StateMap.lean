import Lean

/-! A state map written once and reused by every check of a refinement:

```lean
refinement_map projection c => { active := c.marked }

refinement RefSmall : ConcreteModule.Small => AbstractModule.Small using projection
refinement RefLarge : ConcreteModule.Large => AbstractModule.Large using projection

symbolic_refinement RefSymbolic : ConcreteModule => AbstractModule {
  sorts entry := entry
  state_map using projection
  action_map …
}
```

The map is kept as syntax and elaborated where it is used, against that
check's concrete and abstract states, exactly as if its body had been written
there. So one map serves finite instances of every size and the symbolic check,
and it is type-checked by each check that uses it, not where it is written.

Its block form also says how a concrete instance determines the abstract one,
with `symbolic_refinement`'s `sorts` and `theory_map` clauses, so that
`#refinement_criterion` (`VeilRefinement.Criterion`) can derive the abstract
instance of every finite check from its concrete instance:

```lean
refinement_map projection {
  sorts entry := entry
  theory_map th => { limit := th.limit }
  state_map c => { active := fun e => c.marked e ∧ th.enabled e }
}
```

The `state_map` body (and a relation's clauses) may read the concrete theory
through the `theory_map`'s binder (`th` without one): every check binds it, a
finite check to its instance's theory (`C.I.theory`, read through the port map
on a finite counterpart, `VeilRefinement.PortMap`), a symbolic one to the
theory argument (`StateMap.theoryBinder`).
-/

namespace Veil.ModelChecker.Refinement.Symbolic

syntax symRefSortEntry := atomic(ident " := ") term
syntax symRefSorts := &"sorts" manyIndent(symRefSortEntry)
syntax symRefTheory := &"theory_map" ident " => " term
syntax symRefState := &"state_map" ident+ " => " term

end Veil.ModelChecker.Refinement.Symbolic

namespace Veil.ModelChecker.Refinement
open Lean Elab Command

/-- A stored state map: the concrete-state binder and the body, and, from the
block form, the sort map and the theory map. -/
structure StateMap where
  name : Name
  binder : Syntax
  body : Syntax
  /-- Present for a relation: abstract-state binder and named Boolean clauses. -/
  relation? : Option (Syntax × Array (Name × Syntax)) := none
  /-- `sorts`: each abstract sort or parameter, with the type it takes, written over the concrete sorts. -/
  sortMap : Array (Name × Syntax) := #[]
  /-- `theory_map th => …`: its binder and body. -/
  theoryMap? : Option (Syntax × Syntax) := none
  deriving Inhabited

/-- The name a map's `state_map` body (and relation clauses) read the concrete theory with,
the instance's theory on a finite check, the theory argument on a symbolic one: its
`theory_map`'s binder, else `th` (also when that binder is the concrete state's). -/
def StateMap.theoryBinder (m : StateMap) : Name :=
  match m.theoryMap? with
  | some (b, _) =>
    if b.isIdent && b.getId.eraseMacroScopes != m.binder.getId.eraseMacroScopes then b.getId.eraseMacroScopes
    else `th
  | none => `th

initialize stateMaps : SimplePersistentEnvExtension StateMap (NameMap StateMap) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m s => m.insert s.name s
    addImportedFn := fun es => es.foldl (fun m ss => ss.foldl (fun m s => m.insert s.name s) m) {} }

/-- Declare a state map for `refinement R : C.I => A.I using NAME` and for the
`state_map using NAME` clause of `symbolic_refinement`. -/
syntax (name := refinementMapCmd) "refinement_map " ident ppSpace ident " => " term : command

syntax refMapClause := Symbolic.symRefSorts <|> Symbolic.symRefTheory <|> Symbolic.symRefState

/-- The same, with the sort map and the theory map that `#refinement_criterion`
derives the abstract instance with, in `symbolic_refinement`'s syntax:
`refinement_map NAME { sorts …  theory_map th => …  state_map c => … }`. -/
syntax (name := refinementMapBlockCmd) "refinement_map " ident " {" manyIndent(refMapClause) "}" : command

private def addStateMap (name : Ident) (map : Name → StateMap) : CommandElabM Unit := do
  let full := (← getCurrNamespace) ++ name.getId
  if (stateMaps.getState (← getEnv)).contains full then
    throwErrorAt name "refinement_map {full} is already declared"
  modifyEnv (stateMaps.addEntry · (map full))

@[command_elab refinementMapCmd]
def elabRefinementMap : CommandElab := fun stx => do
  let `(command| refinement_map $name:ident $c:ident => $body:term) := stx
    | throwUnsupportedSyntax
  addStateMap name ({ name := ·, binder := c, body := body })

@[command_elab refinementMapBlockCmd]
def elabRefinementMapBlock : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let mut sortMap : Array (Name × Syntax) := #[]
  let mut theoryMap? : Option (Syntax × Syntax) := none
  let mut stateMap? : Option (Syntax × Syntax) := none
  for cl in stx[3].getArgs do
    let cl := cl[0]
    if cl.isOfKind ``Symbolic.symRefSorts then
      for e in cl[1].getArgs do
        if sortMap.any (·.1 == e[0].getId) then
          throwErrorAt e[0] "`{e[0].getId}` is mapped twice"
        sortMap := sortMap.push (e[0].getId, e[2])
    else if cl.isOfKind ``Symbolic.symRefTheory then
      if theoryMap?.isSome then throwErrorAt cl "a second `theory_map`"
      theoryMap? := some (cl[1], cl[3])
    else if cl.isOfKind ``Symbolic.symRefState then
      if stateMap?.isSome then throwErrorAt cl "a second `state_map`"
      let #[c] := cl[1].getArgs
        | throwErrorAt cl[1] "a refinement_map's state_map reads the concrete state only: `state_map c => …`"
      stateMap? := some (c, cl[3])
    else throwErrorAt cl "unexpected clause"
  let some (binder, body) := stateMap?
    | throwErrorAt name "refinement_map {name.getId}: `state_map c => …` is required"
  addStateMap name ({ name := ·, binder, body, sortMap, theoryMap? })

/-- Named clauses over the concrete and abstract views. Sort/theory maps keep
exactly the same meaning as in the functional block form. -/
syntax refRelationClause := "[" ident "]" term
syntax refRelationClauses := &"clauses" manyIndent(refRelationClause)
syntax refRelationPart := Symbolic.symRefSorts <|> Symbolic.symRefTheory <|> refRelationClauses
syntax (name := refinementRelationCmd) "refinement_relation " ident ppSpace ident ppSpace ident " => " "{"
  manyIndent(refRelationPart) "}" : command

@[command_elab refinementRelationCmd]
def elabRefinementRelation : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let mut sortMap := #[]
  let mut theoryMap? := none
  let mut clauses := #[]
  for part in stx[6].getArgs do
    let part := part[0]
    if part.isOfKind ``Symbolic.symRefSorts then
      for e in part[1].getArgs do
        if sortMap.any (·.1 == e[0].getId) then throwErrorAt e "sort mapped twice"
        sortMap := sortMap.push (e[0].getId, e[2])
    else if part.isOfKind ``Symbolic.symRefTheory then
      if theoryMap?.isSome then throwErrorAt part "a second theory_map"
      theoryMap? := some (part[1], part[3])
    else
      for e in part[1].getArgs do
        if clauses.any (·.1 == e[1].getId) then throwErrorAt e "duplicate relation clause"
        clauses := clauses.push (e[1].getId, e[3])
  if clauses.isEmpty then throwErrorAt name "a refinement_relation needs named clauses"
  addStateMap name ({
    name := ·, binder := stx[2], body := .missing
    relation? := some (stx[3], clauses), sortMap, theoryMap? })

/-- The state map `name` refers to, from the current namespace outwards. -/
def findStateMap (name : Ident) : CommandElabM StateMap := do
  let maps := stateMaps.getState (← getEnv)
  let mut ns ← getCurrNamespace
  repeat
    if let some m := maps.find? (ns ++ name.getId) then return m
    if ns.isAnonymous then break
    ns := ns.getPrefix
  throwErrorAt name "no refinement_map {name.getId}; declare it with \
    `refinement_map {name.getId} c => \{ … }` (in Refinement.lean)"

end Veil.ModelChecker.Refinement
