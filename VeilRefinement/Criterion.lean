import VeilRefinement.Frontend
import VeilRefinement.Symbolic

/-! # Finite instances derived through the refinement map

```lean
#refinement_criterion Checked : ConcreteModule => AbstractModule { entry := Fin 3 } { } using projection
#check_refinement Checked cfg
```

declares what a check file declares by hand, from the concrete instance
alone: the concrete instance `ConcreteModule.Checked` (sorts, then theory, as
`#simulate` takes them), the abstract instance
`AbstractModule.Checked` that the map `projection` derives from it, and the
refinement `Checked : ConcreteModule.Checked => AbstractModule.Checked using
projection`. The checker generates it from a check's criterion, so that a
recorded check runs exactly the instance the criterion names.

The map must be declared in `refinement_map`'s block form whenever the
abstract model needs anything from it (`VeilRefinement.StateMap`), with
`symbolic_refinement`'s clauses and rules:

* `sorts a := T`: each abstract sort or parameter `a` takes the type `T`,
  written over the concrete sorts (`entry`, not `ConcreteModule.entry`). Every
  abstract sort and parameter must be mapped, except an `enum` the abstract
  model declares itself, which keeps its own type and must not be mapped.
* `theory_map th => { … }`: the abstract theory, from the concrete theory
  `th`; it may name either model's enum constants. Required when the abstract
  model has immutable fields; without them the abstract theory is `{ }`.

Nothing is filled in by default: an abstract sort, parameter or theory the map
leaves undetermined is an error, never some instance of its own. Both modules
must be exported (`#register_module`).
-/

namespace Veil.ModelChecker.Refinement
open Lean Elab Command Veil Symbolic

/-- Declare a concrete instance, the abstract instance the state map derives
from it, and the refinement between them. -/
syntax (name := refinementCriterionCmd) "#refinement_criterion " ident " : " ident " => " ident
  ppSpace term:max ppSpace term:max " using " ident : command

/-- An exported, finalized module. -/
private def exportedModule (n : Ident) : CommandElabM Module := do
  let some mod := findExportedModule? (← getEnv) n.getId
    | throwErrorAt n "Veil module {n.getId} has no exported metadata; add `#register_module` after \
        `#gen_spec` in it"
  mod.throwIfSpecNotFinalized
  return mod

private def names (ns : Array Name) : String := ", ".intercalate (ns.map toString).toList

/-- `t` with each concrete sort name `s` replaced by `inst.s`, the type the
concrete instance gives it. -/
private def overConcrete (sorts : Array Name) (inst : Ident) (t : Syntax) : CommandElabM Syntax :=
  t.replaceM fun s => do
    if s.isIdent && sorts.contains s.getId then
      return some (← `(($inst).$(mkIdent s.getId):ident))
    return none

@[command_elab refinementCriterionCmd]
def elabRefinementCriterion : CommandElab := fun stx => do
  let `(command| #refinement_criterion $name:ident : $c:ident => $a:ident $inst:term $th:term using $m:ident) := stx
    | throwUnsupportedSyntax
  let C ← exportedModule c
  let A ← exportedModule a
  let map ← findStateMap m
  let fail {α : Type} (msg : MessageData) : CommandElabM α :=
    throwErrorAt m m!"#refinement_criterion {name.getId}: the refinement_map {m.getId} {msg}"
  -- The map's sorts and theory, checked against the abstract module before anything is declared.
  let aParams := A.parameters.filter fun p => match p.kind with
    | .sort _ | .userParameter => true | _ => false
  for (n, _) in map.sortMap do
    unless aParams.any (·.name == n) do
      fail m!"maps `{n}`, which is not a sort or parameter of {A.name} ({names (aParams.map (·.name))})"
  for (p, k) in A.sortParams do
    if k matches .enumSort && map.sortMap.any (·.1 == p.name) then
      fail m!"maps the abstract enum `{p.name}`; leave it out of `sorts`: it keeps its own constructors"
  let own := abstractOwnSorts A map.sortMap
  for p in aParams do
    unless map.sortMap.any (·.1 == p.name) || own.any (·.name == p.name) do
      fail m!"does not determine the abstract sort or parameter `{p.name}` of {A.name}: add \
        `{p.name} := <a type over the concrete sorts>` under its `sorts`"
  if map.theoryMap?.isNone && !A.immutableComponents.isEmpty then
    fail m!"does not determine the abstract theory: {A.name} has immutable fields \
      {names (A.immutableComponents.map (·.name))}; add `theory_map th => \{ … }`"
  -- Where the refinement declares its instances: below the current
  -- namespace (an auto session bundles each check in a namespace of its own).
  let ns ← getCurrNamespace
  let cNs := ns ++ C.name ++ name.getId
  let aNs := ns ++ A.name ++ name.getId
  let cInst := mkIdent (`_root_ ++ cNs ++ `inst)
  let cSorts := (← C.uninterpretedParamIdents).map (·.getId)
  -- On a finite counterpart, the map's sorts and theory read the concrete model's vocabulary
  -- through its port map (`VeilRefinement.PortMap`); on the concrete model, nothing is rewritten.
  let port := portMapOf? (← getEnv) C.name
  let fields ← map.sortMap.mapM fun (n, t) => do
    let t ← match port with
      | some info => portSortRewrite info cSorts t
      | none => pure t
    `(Lean.Parser.Term.structInstField| $(mkIdent n):ident := $(⟨← overConcrete cSorts cInst t⟩))
  let aInst ← `({ $fields:structInstField,* })
  let aTheory ← match map.theoryMap? with
    | some (thId, body) => do
      let body ← match port with
        | some info => portRewrite info true thId body
        | none => pure body
      let body ← withEnumsOpen C A ⟨← overConcrete cSorts cInst body⟩
      `((fun ($(⟨thId⟩) : $(mkIdent (`_root_ ++ cNs ++ `Theory))) => $body)
          $(mkIdent (`_root_ ++ cNs ++ `theory)))
    | none => `({ })
  Lean.pushScope
  try
    activateScoped C.name
    activateScoped A.name
    declareModelInstance C cNs inst th
    declareModelInstance A aNs aInst aTheory
    let cEndpoint ← `(refinementEndpoint| $(mkIdent (`_root_ ++ cNs)):ident)
    let aEndpoint ← `(refinementEndpoint| $(mkIdent (`_root_ ++ aNs)):ident)
    elabCommand (← `(refinement $name : $cEndpoint => $aEndpoint using $m))
  finally
    Lean.popScope

/-- Check, without elaborating it, that the refinement map `m` reads only what the port map of
the finite counterpart `M` provides (`VeilRefinement.PortMap`): each symbol it reads that the
counterpart lacks is an error, "port_map does not define port_X". Nothing when `M` has no port
map. The checker's diagnostic runs it; a check finds the same errors elaborating the map. -/
syntax (name := portMapCheckCmd) "#inveil_port_map_check " ident ident : command

@[command_elab portMapCheckCmd]
def elabPortMapCheck : CommandElab := fun stx => do
  let `(command| #inveil_port_map_check $c:ident $m:ident) := stx | throwUnsupportedSyntax
  let C ← exportedModule c
  let some info := portMapOf? (← getEnv) C.name | return
  let map ← findStateMap m
  let cSorts := (← C.uninterpretedParamIdents).map (·.getId)
  let attempt (k : CommandElabM Unit) : CommandElabM Unit :=
    try k catch e => logException e
  -- Each piece on its own, so that every missing symbol is reported, not just the first.
  let bodies : Array Syntax := match map.relation? with
    | some (_, clauses) => clauses.map (fun (_, b) => b)
    | none => #[map.body]
  -- A body reads fields through the concrete binder and theory symbols through the theory binder.
  for body in bodies do
    attempt (discard <| portRewrite info false map.binder body)
    attempt (discard <| portRewrite info true (mkIdent map.theoryBinder) body)
  if let some (thId, body) := map.theoryMap? then attempt (discard <| portRewrite info true thId body)
  for (_, t) in map.sortMap do attempt (discard <| portSortRewrite info cSorts t)

/-- The largest size `cardinality` reports. A type with more values is
reported unknown (none), as one with no finite enumeration is: no search
enumerates that many, and a bound over it says no more than none. -/
def maxCardinality : Nat := 2 ^ 64

/-- The most values `cardinality` enumerates, for a type whose size its
structure does not give (a subtype, or a structure with a proof field): only
when the values it filters, its data's, are at most this many. -/
def maxEnumerated : Nat := 2 ^ 16

private def capped (n : Nat) : Option Nat := if n ≤ maxCardinality then some n else none

/-- `b ^ e` within `maxCardinality`, never computing a larger power. -/
private def cappedPow (b e : Nat) : Option Nat :=
  if b ≤ 1 || e == 0 then some (b ^ e) else if e > 64 then none else capped (b ^ e)

private unsafe def evalNatExprUnsafe (e : Expr) : MetaM Nat :=
  Meta.evalExpr Nat (mkConst ``Nat) e

@[implemented_by evalNatExprUnsafe]
private opaque evalNatExpr (e : Expr) : MetaM Nat

private def natValue (e : Expr) : MetaM (Option Nat) := do
  if let some n ← (Meta.evalNat e).run then return some n
  try some <$> evalNatExpr e catch _ => pure none

/-- How many values `Veil.Enumeration` lists for ``ty``; none without an instance. -/
private def enumeratedLength (ty : Expr) : MetaM (Option Nat) := do
  try
    let values ← Meta.mkAppOptM ``Veil.Enumeration.allValues #[ty, none]
    some <$> evalNatExpr (← Meta.mkAppM ``List.length #[values])
  catch _ => pure none

/-- How many values the type ``ty`` has, from its structure, never enumerating
one larger than `maxEnumerated`: `Fin n`, `BitVec n`, functions, `ExtTreeSet`
and `ExtTreeMap` (`2 ^ k` sets, `(v + 1) ^ k` maps over `k` keys), and an
inductive type that is not recursive (an enum's `_IndT`, `Bool`, `Option`,
products, sums, structures), the sum over its constructors of the product of
their fields'. A subtype or a structure with a proof field is enumerated when
its data has at most `maxEnumerated` values. None for anything else (`Nat`, a
dependent field), or past `maxCardinality`. -/
private partial def typeSize (ty : Expr) (fuel : Nat := 64) : MetaM (Option Nat) := do
  let fuel + 1 := fuel | return none
  let orig := ty
  let ty ← Meta.whnf ty
  let size (t : Expr) := typeSize t fuel
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then return none
    let some k ← size d | return none
    let some v ← size b | return none
    return cappedPow v k
  let .const c us := ty.getAppFn | return none
  let args := ty.getAppArgs
  match c, args with
  | ``Fin, #[n] => return (← natValue n).bind capped
  | ``BitVec, #[n] => return (← natValue n).bind (cappedPow 2 ·)
  | ``Std.ExtTreeSet, #[k, _] => return (← size k).bind (cappedPow 2 ·)
  | ``Std.ExtTreeMap, #[k, v, _] =>
    let some k ← size k | return none
    let some v ← size v | return none
    return cappedPow (v + 1) k
  | ``Subtype, #[base, _] =>
    let some n ← size base | return none
    if n ≤ maxEnumerated then enumeratedLength orig else return none
  | _, _ =>
    let some (.inductInfo info) := (← getEnv).find? c | return none
    if info.isRec || info.isNested || info.numIndices != 0 || args.size != info.numParams then return none
    -- Each constructor's data, its proof fields aside; none if a field's type depends on another's.
    let mut total := 0
    let mut proofs := false
    for ctor in info.ctors do
      let ctorTy ← Meta.instantiateForall ((← getConstInfo ctor).instantiateTypeLevelParams us) args
      let some (n, p) ← Meta.forallTelescope ctorTy fun fields _ => do
          let mut n := 1
          let mut p := false
          for field in fields do
            let t ← Meta.inferType field
            if (← Meta.isProp t) then
              p := true
              continue
            if t.hasAnyFVar (fields.contains <| .fvar ·) then return none
            let some k ← size t | return none
            let some m := capped (n * k) | return none
            n := m
          return some (n, p)
        | return none
      let some m := capped (total + n) | return none
      total := m
      proofs := proofs || p
    if !proofs then return some total
    if total ≤ maxEnumerated then enumeratedLength orig else return none

/-- How many values the type ``t`` has (`typeSize`); none when it has no finite
size `typeSize` can tell (an unbounded type such as `Nat`), or more than
`maxCardinality`, or does not elaborate. -/
def cardinality (t : Term) : CommandElabM (Option Nat) := do
  try liftTermElabM do
      let ty ← Term.withoutErrToSorry <| Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      typeSize (← instantiateMVars ty)
  catch _ => pure none

/-- The sizes of module ``M``'s instance ``inst`` (its namespace): each sort's
cardinality, and each state field's mutability, domain and codomain
cardinalities (none where `cardinality` gives none). What a probe reports
before any search (`refinement_probe.sizes`). -/
def instanceSizes (M : Module) (inst : Name) : CommandElabM Json := do
  let instId := mkIdent (`_root_ ++ inst ++ `inst)
  let sorts := M.sortParams
  let overInstance (t : Syntax) : CommandElabM Term := do
    return ⟨← t.replaceM fun s => do
      if s.isIdent then
        if let some (p, k) := sorts.find? (·.1.name == s.getId) then
          return some (← match k with
            | .enumSort => `($(mkIdent (`_root_ ++ M.name ++ Name.toEnumConcreteTypeName p.name)):ident)
            | _ => `(($instId).$(mkIdent p.name):ident))
      return none⟩
  let mut sortCards : Array (String × Json) := #[]
  for (p, _) in sorts do
    let card ← cardinality (← overInstance (mkIdent p.name))
    sortCards := sortCards.push (p.name.toString, toJson card)
  let mut fields : Array Json := #[]
  for sc in M.mutableComponents ++ M.immutableComponents do
    let domain ← sc.domainTerms.mapM fun t => do cardinality (← overInstance t)
    fields := fields.push (Json.mkObj [("name", toJson sc.name.toString), ("mutable", toJson sc.isMutable),
      ("domain", toJson domain), ("codomain", toJson (← cardinality (← overInstance sc.codomainTerm)))])
  return Json.mkObj [("instance", toJson inst.toString), ("sorts", Json.mkObj sortCards.toList),
    ("fields", Json.arr fields)]

/-- After `#refinement_criterion N : C => A …` in the same scope: print the
sizes of both instances it declared (`instanceSizes`) as one JSON line. -/
syntax (name := refinementSizesCmd) "#refinement_sizes " ident " : " ident " => " ident : command

@[command_elab refinementSizesCmd]
def elabRefinementSizes : CommandElab := fun stx => do
  let `(command| #refinement_sizes $name:ident : $c:ident => $a:ident) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  let C ← exportedModule c
  let A ← exportedModule a
  let json := Json.mkObj [("kind", "refinement_sizes"), ("result", "sizes"),
    ("concrete", ← instanceSizes C (ns ++ C.name ++ name.getId)),
    ("abstract", ← instanceSizes A (ns ++ A.name ++ name.getId))]
  IO.println json.compress

end Veil.ModelChecker.Refinement
