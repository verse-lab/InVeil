import Veil

/-! # Fields the explicit-state checker cannot tell apart

A state field takes the executable type `HybridFinmapLike` exactly when some
argument position has no finite enumeration (`Int`, `Nat`, `Option Nat`, a
list, a record, …): Veil's `instEnumerationForIteratedProdAllSomeCheck` of its
label is `false`, and the field's concrete type is chosen by it at `#gen_state`.
Such a field starts as a sparse map (`.concrete`, Veil's `default`), and a
write at a point keeps it one. A wildcard write over such a position
(`f N := false`, at initialization too, or a whole-field write `f := …`) makes
the field `.canonical`, a closure whose `BEq` is always true and whose hash is
a constant: the search merges states that differ only there, counts too few,
and can miss a violation. Every sort is assumed enumerable, so a module's
fields are decided once, whatever instance a profile gives.

Only the second kind is refused (`closureFields`): a hybrid field that no
declaration of the module writes other than at a point (`wildcardWrites`: every
`setSingle` on it fixes every argument) never becomes a closure, so the
checker tells its states apart exactly, by their stored keys. A finite
instance (`FiniteInst.lean`) writes its record-keyed fields so, and its
decision procedures read their stored keys.

`#safety_search` and a validation profile's `#model_check`
(`#harness_finite_fields in`) refuse a module with such a field before they
start (`requireFiniteFields`). A refinement check runs it windowed
(`VeilRefinement.Window`): the executable frontend extracts it with the windowed
enumerations in scope and hashes such a field by its values on the window. -/

namespace Veil.ModelChecker.Refinement
open Lean Meta Elab Command

/-- The mutable fields of `mod` whose executable type is `HybridFinmapLike`. -/
def hybridFields (mod : Veil.Module) : MetaM (Array Name) := do
  let check := mod.name ++ `instEnumerationForIteratedProdAllSomeCheck
  unless (← getEnv).contains check do return #[]
  mod.mutableComponents.filterMapM fun sc => do
    let label := mkConst (mod.name ++ `State ++ `Label ++ sc.name)
    return if (← whnf (mkApp (mkConst check) label)).isConstOf ``Bool.false then some sc.name else none

/-- Whether `pat`, a `FieldUpdatePat` as an assignment elaborates it (`(some a, (some b, ()))`),
fixes every argument; false for a wildcard (`none`) and for anything not such a literal. -/
partial def pointPattern (pat : Expr) : Bool :=
  match pat.consumeMData.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, rest]) => a.consumeMData.isAppOfArity ``Option.some 2 && pointPattern rest
  | (``Unit.unit, #[]) | (``PUnit.unit, #[_]) => true
  | _ => false

/-- Each `(field, declaration)` where a procedure of `mod` writes one of `fields` other than at a
point in every argument. Fails closed: a write counts unless it is shown to be a point write.

* Veil's `FieldRepresentation.setSingle` (every assignment, whole-field writes `f := e` and
  havocs `f := *` included, in an action, the initializer or a procedure) counts unless its
  pattern fixes every argument (`pointPattern`). Its field is read off its domain
  (`State.Label.<field>`); one whose field cannot be read off counts against every field.
* A state built by `State.mk` counts against each of `fields` it is given anything but a copy (a
  variable, a projection of a state), the default (the empty map) or a `setSingle`, checked
  above: a value made another way.
* The closure constructor `HybridFieldType.canonical` anywhere counts against every field. -/
def wildcardWrites (mod : Veil.Module) (fields : Array Name) : MetaM (Array (Name × Name)) := do
  if fields.isEmpty then return #[]
  let labels := fields.map fun f => (mod.name ++ `State ++ `Label ++ f, f)
  -- The definitions of the module's procedures (actions, the initializer, procedures) and those
  -- Veil derives from them (`.ext`, `.do`, `.wp`, …): where the state is written. Not the checker's
  -- own declarations in the module's namespace (an instance's `fromView`, which only an abstract
  -- model, one with no such field, runs).
  let roots := mod.procedures.map (mod.name ++ ·.name)
  let decls := (← getEnv).constants.fold (init := #[]) fun acc n info =>
    match info with
    | .defnInfo v => if roots.any (·.isPrefixOf n) then acc.push (n, v.value) else acc
    | _ => acc
  let found ← IO.mkRef (#[] : Array (Name × Name))
  for (n, value) in decls do
    value.forEachWhere (fun e => e.isAppOf ``Veil.FieldRepresentation.setSingle && e.getAppNumArgs ≥ 5) fun e => do
      let args := e.getAppArgs
      if pointPattern args[4]! then return
      -- The field's label (`State.Label.<field>`) in the update's domain or type.
      let labelPrefix := mod.name ++ `State ++ `Label
      let label := (args.extract 0 4).findSome? fun a =>
        (a.find? fun s => s.isConst && labelPrefix.isPrefixOf s.constName! && s.constName! != labelPrefix).map
          Expr.constName!
      let written : Array (Name × Name) := match label with
        | some l => labels.filter fun (lab, _) => lab == l
        | none => labels
      for (_, f) in written do
        found.modify fun out => if out.contains (f, n) then out else out.push (f, n)
    let stateName := mod.name ++ `State
    let stateFields := getStructureFields (← getEnv) stateName
    let some (.ctorInfo ctor) := (← getEnv).find? (stateName ++ `mk) | return #[]
    -- Its full applications only: `forEachWhere` also visits each partial one, the head of the next.
    value.forEachWhere (fun e => e.isAppOfArity (stateName ++ `mk) (ctor.numParams + ctor.numFields)) fun e => do
      let args := e.getAppArgs
      let base := ctor.numParams
      -- A logical state (`FieldAbstractType`, what proofs read) holds functions, never a closure case.
      if (args.extract 0 base).any (·.getAppFn.isConstOf (mod.name ++ `FieldAbstractType)) then return
      for (field, i) in stateFields.zipIdx do
        unless fields.contains field do continue
        let copied := match args[base + i]? with
          | some a => let a := a.consumeMData
            a.isBVar || a.isFVar || a.isProj || a.isAppOf (stateName ++ field) ||
              a.isAppOf ``Veil.FieldRepresentation.setSingle ||
              -- The default state's field: the empty map (`HybridFieldType`'s `Inhabited`).
              a.isAppOf ``Inhabited.default
          | none => false
        unless copied do
          found.modify fun out => if out.contains (field, n) then out else out.push (field, n)
    value.forEachWhere (·.isConstOf ``Veil.HybridFieldType.canonical) fun _ => do
      for f in fields do
        found.modify fun out => if out.contains (f, n) then out else out.push (f, n)
  found.get

/-- The fields of `mod` the explicit-state checker cannot tell apart: those with no finite
enumeration of an argument (`hybridFields`) that a declaration writes other than at a point
(`wildcardWrites`), and so can become a closure. -/
def closureFields (mod : Veil.Module) : MetaM (Array Name) := do
  let hybrid ← hybridFields mod
  let writes ← wildcardWrites mod hybrid
  return hybrid.filter fun f => writes.any (·.1 == f)

/-- Whether `ty` has no finite enumeration without a window: `Int`, `Nat`, a
list, or a structure, `Option`, product or sum built from one. What makes an
instance's sort windowed. -/
partial def unboundedType (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isConstOf ``Int || ty.isConstOf ``Nat || ty.isAppOfArity ``List 1 then return true
  if ty.isAppOfArity ``Option 1 || ty.isAppOfArity ``Prod 2 || ty.isAppOfArity ``Sum 2 then
    return ← ty.getAppArgs.anyM unboundedType
  let some c := ty.getAppFn.constName? | return false
  unless isStructure (← getEnv) c && ty.getAppNumArgs == 0 do return false
  for field in getStructureFields (← getEnv) c do
    if let some proj := getProjFnForField? (← getEnv) c field then
      if let some info := (← getEnv).find? proj then
        if ← forallTelescope info.type fun _ body => unboundedType body then return true
  return false

/-- The declaration that marks `mod` as extracted windowed although none of its
fields needs it: its plain extraction could not execute a pick or a condition
over a type with no finite enumeration (`Frontend.extractExecutable`). -/
def windowedExtractionMarker (mod : Name) : Name := mod ++ `inveilWindowedExtraction

/-- Whether `mod` runs only windowed: a field the checker cannot tell apart
(`closureFields`), or a pick or condition its plain extraction could not
execute and its windowed one did (`windowedExtractionMarker`). A model that
executes exactly without a window keeps doing so. An instance that gives a
sort a type with no finite enumeration makes its own check windowed too
(`unboundedType`). -/
def windowedExtraction (mod : Veil.Module) : MetaM Bool := do
  unless (← closureFields mod).isEmpty do return true
  return (← getEnv).contains (windowedExtractionMarker mod.name)

/-- Refuse, for `what`, a module with a field the explicit-state checker cannot tell apart. -/
def requireFiniteFields (mod : Veil.Module) (what : String) : CommandElabM Unit := do
  let fields ← liftTermElabM (closureFields mod)
  unless fields.isEmpty do
    let writes ← liftTermElabM (wildcardWrites mod fields)
    let where_ := ", ".intercalate (writes.toList.map fun (f, d) => s!"{f} in {d}")
    throwError "{what}: in module {mod.name}, the field(s) {fields.toList} take an argument of a type \
      with no finite enumeration (such as Int or Nat), and are written for every value of it ({where_}). \
      Veil's explicit-state checker stores such a field, once written for every argument (a wildcard \
      write, at initialization too), as a value it compares as always equal: the search would merge \
      states that differ there, count too few and could miss a violation. Give the argument a finite \
      sort (`type t`, instantiated with `Fin n`), keep a relation as a set of records (`TSet`), or write \
      the field only at points (`f x := v`), which keeps it a map of its stored keys. (An explicit \
      refinement check runs such a model windowed instead.)"

end Veil.ModelChecker.Refinement

namespace Veil.ModelChecker.Refinement.Windowed
open Lean Meta

/-! # Which relativized predicates are exact

A windowed check (`VeilRefinement.Window`) evaluates every quantifier over a
type with no finite enumeration (`Int`, `Nat`, a list) over the window. Such a
predicate is exact on the states the check explored when no step wrote outside
the window (the check disables those, `Model.stepAllowed`), the window holds a
point where every field it reads has its default value (not checked: the
window extends past the theory's constants), and the predicate uses the bound
variable only as an argument of a state field read or of an equality: no
arithmetic, order or theory function on it (`clauseJson`). -/

/-- Whether `ty` is a type a windowed check enumerates over its window: `Int`,
`Nat`, a list, or a sort among `sorts`, which the instance instantiates with
such a type (`unboundedType`). -/
def windowedType (sorts : List Name) (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  if ty.isConstOf ``Int || ty.isConstOf ``Nat || ty.isAppOfArity ``List 1 then return true
  match ty with
  | .fvar id => return sorts.contains (← id.getDecl).userName
  | _ => return false

/-- Whether `f`, applied to the bound variable, reads a state field or compares
it: a projection, a state field (a constant of the module's `State`, or a local
named as a mutable field, as a clause binds them), Veil's field read, or an
equality. -/
private def okHead (stateProj : Name → Bool) (f : Expr) : MetaM Bool := do
  match f with
  | .proj .. => return true
  | .const n _ => return stateProj n || [``Veil.FieldRepresentation.get, ``Eq, ``Ne, ``BEq.beq, ``bne, ``HEq,
      ``Decidable.decide].contains n
  | .fvar id => return stateProj (← id.getDecl).userName
  | _ => return false

/-- Why `x` is used other than as a field read's or an equality's argument in
`e`, if it is. -/
partial def misuse (stateProj : Name → Bool) (x : Expr) (e : Expr) : MetaM (Option String) := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if args.any (· == x) && !(← okHead stateProj f) then
      return some s!"its bound variable is an argument of {match f with | .const n _ => n.toString | _ => "a local function"}"
    for a in args do
      if let some r ← misuse stateProj x a then return some r
    if f != x then misuse stateProj x f else return none
  | .lam n t b bi | .forallE n t b bi =>
    if let some r ← misuse stateProj x t then return some r
    withLocalDecl n bi t fun y => misuse stateProj x (b.instantiate1 y)
  | .letE n t v b _ =>
    if let some r ← misuse stateProj x v then return some r
    withLetDecl n t v fun y => misuse stateProj x (b.instantiate1 y)
  | .mdata _ b => misuse stateProj x b
  | .proj _ _ b => misuse stateProj x b
  | _ => return none

/-- The quantifiers over windowed types in `e`, each with why it is
approximate, if it is. -/
partial def quantifiers (sorts : List Name) (stateProj : Name → Bool) (e : Expr) : MetaM (Array (Option String)) := do
  let visit (n : Name) (t b : Expr) (bi : BinderInfo) (quantified : Bool) : MetaM (Array (Option String)) :=
    withLocalDecl n bi t fun x => do
      let body := b.instantiate1 x
      let here ← if quantified then pure #[← misuse stateProj x body] else pure #[]
      return here ++ (← quantifiers sorts stateProj body)
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``Exists && args.size == 2 then
      if let .lam n t b bi := args[1]! then
        if ← windowedType sorts t then return ← visit n t b bi true
    let mut out := #[]
    for a in e.getAppArgs do out := out ++ (← quantifiers sorts stateProj a)
    return out ++ (← quantifiers sorts stateProj f)
  | .forallE n t b bi =>
    let quantified ← (do pure ((← windowedType sorts t) && (← isProp e))) <|> pure false
    let pre ← quantifiers sorts stateProj t
    return pre ++ (← visit n t b bi quantified)
  | .lam n t b bi => return (← quantifiers sorts stateProj t) ++ (← visit n t b bi false)
  | .letE n t v b _ =>
    let pre := (← quantifiers sorts stateProj t) ++ (← quantifiers sorts stateProj v)
    withLetDecl n t v fun y => return pre ++ (← quantifiers sorts stateProj (b.instantiate1 y))
  | .mdata _ b | .proj _ _ b => quantifiers sorts stateProj b
  | _ => return #[]

/-- One relativized clause (`kind`: `safety`, an `action`'s guards and
conditions) as a windowed check reports it: how many quantifiers over windowed
types it has, and whether evaluating them over the window is exact. None when
it has none. -/
def clauseJson (sorts : List Name) (stateProj : Name → Bool) (kind : String) (name : Name) (decl : Name) : MetaM (Option Json) := do
  let some info := (← getEnv).find? decl | return none
  let exprs := #[info.type] ++ (info.value?.map (#[·]) |>.getD #[])
  let found ← exprs.foldlM (init := #[]) fun out e => return out ++ (← quantifiers sorts stateProj e)
  if found.isEmpty then return none
  let reasons := found.filterMap id
  return some <| Json.mkObj ([("clause", toJson name.toString), ("kind", toJson kind),
    ("quantifiers", toJson found.size), ("exactness", if reasons.isEmpty then "exact" else "approximate")] ++
    (if reasons.isEmpty then [] else [("reason", toJson reasons[0]!)]))

/-- The relativized clauses of `mod`: its safety clauses and its actions. -/
def clausesJson (mod : Veil.Module) (sorts : List Name := []) : MetaM Json := do
  let fields := mod.mutableComponents.map (·.name)
  let stateProj := fun (n : Name) => (mod.name ++ `State).isPrefixOf n || fields.contains n
  let mut out := #[]
  for s in mod.assumptions do
    if let some j ← clauseJson sorts stateProj "assumption" s.name (mod.name ++ s.name) then out := out.push j
  for s in mod.safeties do
    if let some j ← clauseJson sorts stateProj "safety" s.name (mod.name ++ s.name) then out := out.push j
  for a in mod.actions do
    if let some j ← clauseJson sorts stateProj "action" a.name (mod.name ++ a.name) then out := out.push j
  return Json.arr out

end Veil.ModelChecker.Refinement.Windowed
