import Veil
import VeilRefinement.Registry
import VeilRefinement.StateMap
import VeilRefinement.Result
import VeilRefinement.Native

/-!
# Symbolic bounded refinement checking

`symbolic_refinement` declares a forward simulation between two Veil modules
(a concrete module `C` and an abstract module `A`) and `#check_refinement_bmc`
checks it with SMT, for *all* sizes of the uninterpreted sorts, along every
concrete execution of bounded length.

```lean
symbolic_refinement R : ConcreteModule => AbstractModule {
  sorts entry := entry
  state_map c => { active := c.marked }
  action_map
    Toggle e => Flip e       -- witness for the abstract parameter
    Annotate e => stutter    -- projection must not change
    -- `C x => B x | stutter`: that step, or no change to the projection
    -- `C => any`: any abstract step or no change (also what unlisted actions get)
}
#check_refinement_bmc R (depth := 4)
```

## Obligations

Write `P(st)` for the projection (`state_map`) and `T(th)` for the theory map.

* `assumptions`: `C.assumptions th → A.assumptions (T th)`.
* `initial` (depth 0): `C.assumptions th ∧ C.init th s₀ → A.init (T th) (P s₀)`.
* `step` (depth `d ≥ 1`): along `C.init th s₀ ∧ C.tr th s₀ s₁ ∧ … ∧ C.tr th s_{d-1} s_d`,
  the *last* concrete step must be matched, according to its action:
  - `stutter`:   `P s_{d-1} = P s_d`;
  - `B ws`:      `A.tr (T th) (P s_{d-1}) (B ws) (P s_d)`; a missing witness (or
                 `_`) is existentially quantified;
  - `B ws | stutter`: the `B ws` step, or `P s_{d-1} = P s_d`;
  - `any`:       stutter, or some abstract step of any action and parameters.

Each query asks for a violation, i.e. it is the negation of the obligation,
stated as `∀ …, ¬ (…)` exactly like Veil's `unsat trace`.  The abstract pre-
and post-states and the abstract theory are separate variables (`ast0`,
`ast1`, `ath`) glued pointwise to the projection, which keeps the SMT query
first order (no lambdas) and lets the counterexample show the projected states
directly.  The first SAT query is a shortest counterexample; `unknown` is
never reported as success.

## Running

The SMT backend is a precompiled native module: run files with `lake lean`
(not `lake env lean`).  Each check logs a readable verdict (an error on a
violation or an inconclusive answer, as `unsat trace` does) and prints one
JSON object (`"kind": "refinement_bmc"`) on stdout.  Options of
`#check_refinement_bmc`:

* `(depth := k)`: check depths `0..k` (default 4);
* `(timeout := s)`: solver timeout per query and attempt, in seconds;
* `(fmf := auto | on | off)`: cvc5 finite model finding.  `auto` (default)
  first tries without it, which refutes much faster, and on `unknown` retries
  with it, which is what finds counterexample models;
* `(expect := holds | unknown | violation initial | violation assumptions |
  violation <d>)`: turn the check into a test (error iff the verdict differs);
* `(show_queries := true)`: log each query as a `theorem … := by …`.

## Enums, helpers, property transfer

* An abstract `enum` left out of `sorts` stays the abstract model's own sort,
  quantified in every query together with its constants and axioms. Enum
  constants of both models may be written unqualified in the maps and in
  witnesses. Enums are type variables here, not inductive types, so a map
  between enums is an `if` chain; a helper definition used by the maps must be
  listed in an `unfold f g` clause.
* `state_map using NAME` takes the map declared by `refinement_map NAME c => …`
  (`VeilRefinement/StateMap.lean`), the one the finite checks reuse too.
* `property  c => a₁, a₂` and `#check_refinement_transfer` check that the
  concrete `safety` clauses follow from the abstract ones through the
  projection (see the section "Property transfer" below).
-/

namespace Veil.ModelChecker.Refinement.Symbolic
open Lean Elab Command Term Meta Veil

/-! ## Specification -/

/-- What a concrete action must correspond to. -/
inductive Target where
  | any
  | stutter
  /-- An abstract action with optional witness terms (empty = all existential;
  a `_` hole = that parameter is existential). `orStutter` (`B ws | stutter`)
  also accepts a step that leaves the projection unchanged. -/
  | action (name : Name) (witnesses : Array Syntax) (orStutter : Bool)
deriving Inhabited

structure ActionEntry where
  concrete : Name
  /-- Names the user gave to the concrete action's parameters (possibly `_`). -/
  binders : Array Syntax
  target : Target
deriving Inhabited

structure Spec where
  name : Name
  concrete : Name
  «abstract» : Name
  /-- Every abstract sort / user parameter ↦ a term over the concrete ones. -/
  sortMap : Array (Name × Syntax)
  stateMapFn : Name
  relationFn : Option Name := none
  theoryMapFn : Name
  actionMap : Array ActionEntry
  /-- Property transfer: concrete `safety` clause ↦ the abstract `safety`
  clauses it is derived from. `none` (no `property` block): every concrete
  clause from all abstract ones. With a block, only the listed clauses are
  checked; the others are reported as `not_covered`. -/
  propertyMap : Option (Array (Name × Array Name)) := none
  /-- Helper definitions used by the maps, unfolded before the SMT call. -/
  unfold : Array Name := #[]
deriving Inhabited

initialize symbolicSpecs : SimplePersistentEnvExtension Spec (NameMap Spec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m s => m.insert s.name s
    addImportedFn := fun es => es.foldl (fun m ss => ss.foldl (fun m s => m.insert s.name s) m) {} }

def findSpec? (env : Environment) (n : Name) : Option Spec :=
  (symbolicSpecs.getState env).find? n

/-- The `symbolic_refinement` that `n` names in namespace `ns`: `ns ++ n`, else
the same in each enclosing namespace, up to the root. -/
def resolveSpec? (env : Environment) (ns n : Name) : Option Spec :=
  match ns with
  | .anonymous => findSpec? env n
  | .str p _ | .num p _ => findSpec? env (ns ++ n) <|> resolveSpec? env p n

/-- The `symbolic_refinement` `nm` names in the current namespace (`resolveSpec?`). -/
def lookupSpec [Monad m] [MonadEnv m] [MonadResolveName m] [MonadError m] (nm : Ident) : m Spec := do
  let some spec := resolveSpec? (← getEnv) (← getCurrNamespace) nm.getId
    | throwErrorAt nm "no symbolic_refinement named {nm.getId}"
  return spec

/-! ## Syntax

The `sorts`, `theory_map` and `state_map` clauses are declared in
`VeilRefinement.StateMap`: `refinement_map`'s block form takes them too. -/

-- `any` is a token wherever Veil is imported (its trace syntax `any 3 actions`),
-- so it is accepted here as a token rather than as an identifier.
syntax symRefActionEntry :=
  ident (ppSpace colGt binderIdent)* " => " (ident <|> "any") (ppSpace colGt term:max)* (" | " &"stutter")?

/-- `state_map using NAME`: the map declared by `refinement_map NAME c => …`. -/
syntax symRefStateUsing := atomic(&"state_map" " using ") ident
syntax symRefRelationUsing := atomic(&"state_relation" " using ") ident
syntax symRefActions := &"action_map" manyIndent(symRefActionEntry)
syntax symRefPropEntry := atomic(ident " => ") sepBy1(ident, ", ")
syntax symRefProperty := &"property" manyIndent(symRefPropEntry)
syntax symRefUnfold := &"unfold" (ppSpace colGt ident)+
syntax symRefClause := symRefSorts <|> symRefTheory <|> symRefRelationUsing <|> symRefStateUsing <|> symRefState <|> symRefActions <|>
  symRefProperty <|> symRefUnfold

/-- Declare a forward simulation from concrete Veil module `C` to abstract
module `A` for symbolic checking with `#check_refinement_bmc`. -/
syntax (name := symbolicRefinementCmd)
  "symbolic_refinement " ident " : " ident " => " ident " {" manyIndent(symRefClause) "}" : command

syntax symRefOpt := "(" ident " := " term ")"

/-- Bounded symbolic check of a `symbolic_refinement`: for every depth
`d = 0..depth`, ask the SMT solver for a concrete execution of length `d`
whose last step (or initial state, or theory) violates the simulation. -/
syntax (name := checkRefinementBmcCmd) "#check_refinement_bmc " ident (ppSpace symRefOpt)* : command

/-- Property transfer check of a `symbolic_refinement`: for every concrete
`safety` clause `P_C`, is `C.assumptions th ∧ P_A (theory_map th) (state_map th s) → P_C th s`
valid (for all theories and states, not only reachable ones)? Failing clauses are
classified by a bounded reachability query on the concrete model alone. -/
syntax (name := checkRefinementTransferCmd) "#check_refinement_transfer " ident (ppSpace symRefOpt)* : command

/-- Bounded model checking of the current module's own `safety` clauses (see
"Safety BMC" below). Options: `(depth := k)`, `(timeout := s)`, `(fmf := …)`,
`(clauses := all)` (its `invariant` clauses too). -/
syntax (name := safetyBmcCmd) "#safety_bmc" (ppSpace symRefOpt)* : command

/-! ## Helpers -/

private def throwIfMissing (env : Environment) (n : Name) (hint : String) : CommandElabM Unit := do
  unless env.contains n do throwError "{n} not found. {hint}"

/-- Qualify identifiers that only resolve inside module `ns` (e.g. an enum
class `role_EnumClass` in a module parameter's type). -/
def qualifyIn (env : Environment) (ns : Name) (stx : Syntax) : Syntax :=
  Id.run <| stx.replaceM fun s => pure <| match s with
    | .ident _ _ n _ =>
      let n := n.eraseMacroScopes
      if !n.isAnonymous && env.contains (ns ++ n) then some (mkIdent (ns ++ n)) else none
    | _ => none

/-- A `(name := true)` option value. -/
def isTrueOpt (v : Syntax) : Bool :=
  v.isOfKind ``Lean.Parser.Term.trueVal || (v.isIdent && v.getId == `true)

/-- The `(key := value)` options of a command (the `many` node `opts`, whose items
are of kind `kind`): each one with its key and value. A key that is not an
identifier is a keyword (`show`), given by its text. -/
def optEntries (kind : SyntaxNodeKind) (opts : Syntax) : Array (Syntax × String × Syntax) :=
  opts.getArgs.map fun o =>
    let o := if o.isOfKind kind then o else o[0]
    let key := if o[1].isIdent then o[1].getId.toString else ((o[1].reprint.getD "").trimAscii.toString)
    (o, key, o[3])

/-- Replace identifiers by terms, simultaneously (a replacement is not rewritten again). -/
def substIdents (stx : Syntax) (subst : Array (Name × Syntax)) : Syntax :=
  Id.run <| stx.replaceM fun s => pure <| match s with
    | .ident _ _ n _ => (subst.find? (·.1 == n.eraseMacroScopes)).map (·.2)
    | _ => none

def getModule (n : Name) : CommandElabM Module := do
  let some mod := findExportedModule? (← getEnv) n
    | throwError "Veil module {n} has no exported metadata; add `#register_module` after `#gen_spec` in it"
  mod.throwIfSpecNotFinalized
  if mod._vcGenerationDeferred then
    throwError "Veil module {n} deferred its verification definitions (veil.deferVCGeneration); \
      run a verification command such as `#check_invariants` in it before `#register_module`"
  throwIfMissing (← getEnv) (n ++ assembledRTSName) "Was `#gen_spec` run in the module?"
  return mod

/-- The module `n`, like `getModule`; but if `n` is the Veil module being
declared, that module, whose state must be defined (`#gen_state`). This lets
`symbolic_refinement` be declared inside the concrete module before its
`#gen_spec`. -/
def getModuleOrCurrent (n : Name) : CommandElabM Module := do
  if let some cur := (← localEnv.get).currentModule then
    if cur.name == n then
      unless cur.isStateDefined do
        throwError "Veil module {n}: declare its state (`#gen_state`) before a symbolic_refinement that uses it"
      return cur
  getModule n

/-- Module binders as TraceLang collects them: sorts, user parameters, sort
assumptions (`DecidableEq`, `Inhabited`, enum classes) and user typeclasses. -/
def moduleBinders (mod : Module) : CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let env ← getEnv
  let sortBinders ← mod.uninterpretedParamBinders
  let tcParams := mod.parameters.filter fun p => match p.kind with
    | .moduleTypeclass .sortAssumption | .moduleTypeclass .userDefined => true
    | _ => false
  let tcBinders ← tcParams.mapM (·.binder)
  return (sortBinders ++ tcBinders).map fun b => ⟨qualifyIn env mod.name b⟩

def arity (sc : StateComponent) : Nat := sc.domainTerms.size

def mkVars (pfx : String) (n : Nat) : Array Ident :=
  (Array.range n).map fun i => mkIdent (Name.mkSimple s!"{pfx}{i}")

/-- `x.f` for a structure-valued term `x`. -/
def proj (x : Term) (f : Name) : CommandElabM Term := `(($x).$(mkIdent f):ident)

/-- `∀ xs, lhs.f xs = rhs.f xs` for every component, conjoined. -/
def pointwiseEq (comps : Array StateComponent) (lhs rhs : Term) : CommandElabM Term := do
  let eqs ← comps.mapM fun sc => do
    let xs := mkVars "_x" (arity sc)
    let l ← proj lhs sc.name
    let r ← proj rhs sc.name
    if xs.isEmpty then `(($l) = ($r))
    else `(∀ $[$xs:ident]*, ($l $xs*) = ($r $xs*))
  repeatedAnd eqs

/-- Identifiers occurring in a piece of syntax. -/
partial def identsIn (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ n _ => #[n.eraseMacroScopes]
  | .node _ _ args => args.flatMap identsIn
  | _ => #[]

/-- Abstract-only enum sorts: `enum`s of `A` not mapped under `sorts`. They stay
`A`'s own sorts in every query, quantified together with `A`'s enum instance
(constructors, distinctness and completeness) and sort assumptions. -/
def abstractOwnSorts (A : Module) (sortMap : Array (Name × Syntax)) : Array Parameter :=
  A.sortParams.filterMap fun (p, k) =>
    if k matches .enumSort && !sortMap.any (·.1 == p.name) then some p else none

/-- The binders for the abstract-only sorts: the sorts themselves and the
typeclass parameters of `A` that mention them. -/
def abstractOwnBinders (A : Module) (own : Array Parameter) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let env ← getEnv
  let names := own.map (·.name)
  let tcParams := A.parameters.filter fun p => (match p.kind with
    | .moduleTypeclass .sortAssumption | .moduleTypeclass .userDefined => true
    | _ => false) && (identsIn p.type).any names.contains
  let bs ← (own ++ tcParams).mapM (·.binder)
  return bs.map fun b => ⟨qualifyIn env A.name b⟩

/-- `open` the enum-constructor namespaces of both modules around a user term,
so that it can write `Leader` for the concrete or abstract enum constant. -/
def withEnumsOpen (C A : Module) (t : Term) : CommandElabM Term := do
  let ns := #[C, A].flatMap fun m => (m.sortParams.filter (·.2 matches .enumSort)).map fun (p, _) =>
    mkIdent (m.name ++ Name.toEnumClass p.name)
  if ns.isEmpty then return t
  `((open $[$ns]* in $t))

/-- The context of one check: both modules and the shared syntax pieces. -/
structure Ctx where
  spec : Spec
  C : Module
  A : Module
  cSorts : Array Ident
  cBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  /-- `cBinders` plus the binders of the abstract-only sorts. -/
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  /-- Sort arguments of `stateMap`/`theoryMap`: the concrete sorts, then the abstract-only ones. -/
  mapArgs : Array Term
  aArgs : Array Term
  cRts : Term
  aRts : Term
  cTheoryT : Term
  cStateT : Term
  aTheoryT : Term
  aStateT : Term

def mkCtx (spec : Spec) (allowCurrent : Bool := false) : CommandElabM Ctx := do
  let get := if allowCurrent then getModuleOrCurrent else getModule
  let C ← get spec.concrete
  let A ← get spec.abstract
  let cSorts ← C.uninterpretedParamIdents
  let cBinders ← moduleBinders C
  let aParams := A.parameters.filter fun p => match p.kind with
    | .sort _ | .userParameter => true | _ => false
  let own := abstractOwnSorts A spec.sortMap
  let cNames := (← C.uninterpretedParamIdents).map (·.getId)
  for p in own do
    if cNames.contains p.name then
      throwError "symbolic_refinement {spec.name}: the abstract enum `{p.name}` has the same name as a \
        concrete sort; rename one of them"
  let aArgs ← aParams.mapM fun p => do
    match spec.sortMap.find? (·.1 == p.name) with
    | some (_, t) => pure (⟨t⟩ : Term)
    | none =>
      if own.any (·.name == p.name) then pure (⟨mkIdent p.name⟩ : Term)
      else throwError "symbolic_refinement {spec.name}: abstract sort/parameter `{p.name}` of {A.name} \
        is not mapped; add `{p.name} := <concrete sort>` under `sorts`"
  let ownBinders ← abstractOwnBinders A own
  let cDisp ← `(@$(mkIdent (C.name ++ fieldAbstractDispatcherName)) $cSorts*)
  let aDisp ← `(@$(mkIdent (A.name ++ fieldAbstractDispatcherName)) $aArgs*)
  return {
    spec, C, A, cSorts, cBinders, aArgs
    binders := cBinders ++ ownBinders
    mapArgs := cSorts.map (⟨·⟩) ++ own.map fun p => ⟨mkIdent p.name⟩
    cRts := ← `(@$(mkIdent (C.name ++ assembledRTSName)) $cSorts*)
    aRts := ← `(@$(mkIdent (A.name ++ assembledRTSName)) $aArgs*)
    cTheoryT := ← `(@$(mkIdent (C.name ++ theoryName)) $cSorts*)
    cStateT := ← `($(mkIdent (C.name ++ stateName)) $cDisp)
    aTheoryT := ← `(@$(mkIdent (A.name ++ theoryName)) $aArgs*)
    aStateT := ← `($(mkIdent (A.name ++ stateName)) $aDisp)
  }

/-! ## Declaration -/

/-- The target of an `action_map` entry: an identifier, or the `any` token. -/
private def targetName (tgt : Syntax) : Name :=
  if tgt.isIdent then tgt.getId else `any

private def parseTarget (tgt : Syntax) (ws : Array Syntax) (orStutter : Bool) : CommandElabM Target :=
  match targetName tgt with
  | `any =>
    if orStutter then throwErrorAt tgt "`any` already allows a stutter; drop `| stutter`"
    else if !ws.isEmpty then throwErrorAt tgt "`any` takes no witnesses"
    else pure .any
  | `stutter =>
    if orStutter then throwErrorAt tgt "`| stutter` goes after an abstract action, e.g. `Grant n | stutter`"
    else if !ws.isEmpty then pure (.action `stutter ws false)
    else pure .stutter
  | n => pure (.action n ws orStutter)

@[command_elab symbolicRefinementCmd]
def elabSymbolicRefinement : CommandElab := fun stx => do
  let `(command| symbolic_refinement $nm:ident : $c:ident => $a:ident { $clauses* }) := stx
    | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  let fullName := ns ++ nm.getId
  let C ← getModuleOrCurrent c.getId
  let A ← getModuleOrCurrent a.getId
  let mut sortMap : Array (Name × Syntax) := #[]
  let mut theoryMap? : Option (Ident × Term) := none
  let mut stateMap? : Option (Option Ident × Ident × Term) := none
  let mut sharedMap? : Option StateMap := none
  let mut relationMap? : Option StateMap := none
  let mut actionMap : Array ActionEntry := #[]
  let mut propertyMap : Option (Array (Name × Array Name)) := none
  let mut unfold : Array Name := #[]
  for cl in clauses do
    let cl := cl.raw[0]
    if cl.isOfKind ``symRefSorts then
      for e in cl[1].getArgs do
        sortMap := sortMap.push (e[0].getId, e[2])
    else if cl.isOfKind ``symRefTheory then
      theoryMap? := some (⟨cl[1]⟩, ⟨cl[3]⟩)
    else if cl.isOfKind ``symRefState then
      let ids := cl[1].getArgs.map (⟨·⟩ : Syntax → Ident)
      match ids with
      | #[cId] => stateMap? := some (none, cId, ⟨cl[3]⟩)
      | #[thId, cId] => stateMap? := some (some thId, cId, ⟨cl[3]⟩)
      | _ => throwErrorAt cl[1] "state_map expects `c => …` or `th c => …`"
    else if cl.isOfKind ``symRefStateUsing then
      let map ← Veil.ModelChecker.Refinement.findStateMap ⟨cl[2]⟩
      if map.relation?.isSome then throwErrorAt cl "use state_relation using for a refinement_relation"
      sharedMap? := some map
      -- Its body reads the theory as a finite check binds it (`StateMap.theoryBinder`).
      stateMap? := some (some (mkIdent map.theoryBinder), ⟨map.binder⟩, ⟨map.body⟩)
    else if cl.isOfKind ``symRefRelationUsing then
      let map ← Veil.ModelChecker.Refinement.findStateMap ⟨cl[2]⟩
      if map.relation?.isNone then throwErrorAt cl "state_relation requires a refinement_relation"
      if relationMap?.isSome then throwErrorAt cl "a second state_relation"
      relationMap? := some map
    else if cl.isOfKind ``symRefActions then
      for e in cl[1].getArgs do
        let cAct := e[0].getId
        let binders := e[1].getArgs
        let tgt := e[3]
        let ws := e[4].getArgs
        let orStutter := !e[5].isNone
        unless C.actions.any (·.name == cAct) do
          throwErrorAt e[0] "{cAct} is not an action of {C.name}; actions: {C.actions.map (·.name)}"
        if actionMap.any (·.concrete == cAct) then
          throwErrorAt e[0] "{cAct} is mapped twice"
        let proc := (C.actions.find? (·.name == cAct)).get!
        let (_, cps) ← C.declarationAllParams proc.name proc.declarationKind
        unless binders.isEmpty || binders.size == cps.size do
          throwErrorAt e[0] "{cAct} takes {cps.size} parameter(s) ({cps.map (·.name)}); bind all or none"
        let target ← parseTarget tgt ws orStutter
        if let .action b ws _ := target then
          let some bProc := A.actions.find? (·.name == b)
            | throwErrorAt tgt "{b} is not an action of {A.name} (nor `stutter`/`any`); actions: {A.actions.map (·.name)}"
          let (_, bps) ← A.declarationAllParams bProc.name bProc.declarationKind
          unless ws.isEmpty || ws.size == bps.size do
            throwErrorAt tgt "{b} takes {bps.size} parameter(s) ({bps.map (·.name)}); give all witnesses (use `_` for any) or none"
          if binders.isEmpty && ws.any (!·.isOfKind ``Lean.Parser.Term.hole) then
            throwErrorAt e[0] "witness terms for {b} refer to {cAct}'s parameters; name them, e.g. `{cAct} x => {b} x`"
        actionMap := actionMap.push { concrete := cAct, binders, target }
    else if cl.isOfKind ``symRefProperty then
      if propertyMap.isNone then propertyMap := some #[]
      let cSafeties := (C.assertions.filter (·.kind == .safety)).map (·.name)
      let aSafeties := (A.assertions.filter (·.kind == .safety)).map (·.name)
      for e in cl[1].getArgs do
        let cName := e[0].getId
        unless cSafeties.contains cName do
          throwErrorAt e[0] "{cName} is not a safety clause of {C.name}; its safety clauses: {cSafeties}"
        if (propertyMap.getD #[]).any (·.1 == cName) then
          throwErrorAt e[0] "{cName} is mapped twice"
        let aIds := e[2].getSepArgs
        for a in aIds do
          unless aSafeties.contains a.getId do
            throwErrorAt a "{a.getId} is not a safety clause of {A.name}; its safety clauses: {aSafeties}"
        propertyMap := some ((propertyMap.getD #[]).push (cName, aIds.map (·.getId)))
    else if cl.isOfKind ``symRefUnfold then
      for i in cl[1].getArgs do
        unfold := unfold.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i)
    else throwErrorAt cl "unexpected clause"
  if let some map := sharedMap? <|> relationMap? then
    if sortMap.isEmpty then sortMap := map.sortMap
    if theoryMap?.isNone then theoryMap? := map.theoryMap?.map fun (x, b) => (⟨x⟩, ⟨b⟩)
  if stateMap?.isSome && relationMap?.isSome then throwError "choose state_map or state_relation"
  if stateMap?.isNone && relationMap?.isNone then throwError "state_map or state_relation is required"
  let (thId?, cId, smBody) := stateMap?.getD (none, mkIdent `c, ⟨Syntax.missing⟩)
  -- Sort map sanity: every abstract sort/parameter mapped, nothing unknown.
  let aParamNames := A.parameters.filterMap fun p => match p.kind with
    | .sort _ | .userParameter => some p.name | _ => none
  for (n, t) in sortMap do
    unless aParamNames.contains n do
      throwErrorAt t "`{n}` is not a sort or parameter of {A.name} ({aParamNames})"
  for p in A.sortParams do
    if p.2 matches .enumSort && sortMap.any (·.1 == p.1.name) then
      throwError "symbolic_refinement: the abstract enum `{p.1.name}` cannot be mapped to a concrete sort \
        (its constructors would be unrelated to the concrete ones). Leave it out of `sorts`: it then stays \
        an abstract-only sort, and `state_map` can compute it, e.g. by `if … then Running else Stopped`"
  let spec : Spec := {
    name := fullName, concrete := C.name, «abstract» := A.name, sortMap,
    stateMapFn := if relationMap?.isSome then .anonymous else fullName ++ `stateMap,
    relationFn := if relationMap?.isSome then some (fullName ++ `stateRelation) else none,
    theoryMapFn := fullName ++ `theoryMap, actionMap,
    propertyMap, unfold }
  let ctx ← mkCtx spec (allowCurrent := true)
  -- Elaborate the projections as definitions, so that type errors surface here.
  let thId := thId?.getD (mkIdent `th)
  let tmBody ← match theoryMap? with
    | some (thId', body) =>
      `((fun ($thId' : $(ctx.cTheoryT)) => ($(← withEnumsOpen C A body) : $(ctx.aTheoryT))) $thId)
    | none =>
      unless A.immutableComponents.isEmpty do
        throwError "symbolic_refinement {nm.getId}: {A.name} has immutable fields \
          {A.immutableComponents.map (·.name)}; give a `theory_map th => \{ … }`"
      `(({} : $(ctx.aTheoryT)))
  let binders := ctx.binders
  -- `noncomputable`: the maps are only reasoned about (SMT queries, transfer
  -- proofs), never run, and may use classical choice, e.g. `decide` of a
  -- `Relation.TransGen` over an unbounded sort.
  elabCommand (← `(command|
    noncomputable def $(mkIdent (nm.getId ++ `theoryMap)) $[$binders]* ($thId : $(ctx.cTheoryT)) : $(ctx.aTheoryT) := $tmBody))
  if let some map := relationMap? then
    let some (abinder, clauses) := map.relation? | throwError "missing relation clauses"
    let terms ← clauses.mapM fun (_, body) => withEnumsOpen C A ⟨body⟩
    let body ← repeatedAnd terms
    elabCommand (← `(command|
      noncomputable def $(mkIdent (nm.getId ++ `stateRelation)) $[$binders]* ($(mkIdent map.theoryBinder) : $(ctx.cTheoryT))
          ($(⟨map.binder⟩):ident : $(ctx.cStateT)) ($(⟨abinder⟩):ident : $(ctx.aStateT)) : Prop := $body))
  else
    let smBody ← withEnumsOpen C A smBody
    elabCommand (← `(command|
      noncomputable def $(mkIdent (nm.getId ++ `stateMap)) $[$binders]* ($thId : $(ctx.cTheoryT)) ($cId : $(ctx.cStateT)) :
          $(ctx.aStateT) := $smBody))
  modifyEnv (symbolicSpecs.addEntry · spec)

/-! ## Query construction -/

def tagIdent (i : Nat) : Ident := mkIdent (Name.mkSimple s!"_tr{i}_tag")
def stIdent (i : Nat) : Ident := mkIdent (Name.mkSimple s!"st{i}")
def astIdent (i : Nat) : Ident := mkIdent (Name.mkSimple s!"ast{i}")
def thIdent : Ident := mkIdent `th
def athIdent : Ident := mkIdent `ath

/-- Parameter binders `_tr{i}_act_{a}_arg{j}_{p}` (TraceLang's any-action naming,
which `buildTraceFromModel` understands). -/
def stepParams (ctx : Ctx) (i : Nat) (act : ProcedureSpecification) :
    CommandElabM (Array Ident × Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let (_, ps) ← ctx.C.declarationAllParams act.name act.declarationKind
  let env ← getEnv
  let res ← ps.mapIdxM fun j p => do
    let x := mkIdent (Name.mkSimple s!"_tr{i}_act_{act.name}_arg{j}_{p.name.eraseMacroScopes}")
    let ty : Term := ⟨qualifyIn env ctx.C.name p.type⟩
    return (x, ← `(bracketedBinder| ($x : $ty)))
  return (res.map (·.1), res.map (·.2))

def ctxCLabel (ctx : Ctx) (act : Name) (args : Array Ident) : CommandElabM Term :=
  `(($(mkIdent (ctx.C.name ++ labelTypeName ++ act)) $args*))

def stepTr (ctx : Ctx) (i : Nat) (act : ProcedureSpecification) (args : Array Ident) : CommandElabM Term := do
  let tag := mkIdent (actionTagEnumInstName ++ act.name)
  `($(tagIdent i) = $tag ∧ ($(ctx.cRts)).$(mkIdent `tr):ident $thIdent $(stIdent (i-1)) $(← ctxCLabel ctx act.name args) $(stIdent i))

def aStep (ctx : Ctx) (act : Name) (args : Array Term) : CommandElabM Term :=
  `(($(ctx.aRts)).$(mkIdent `tr):ident $athIdent $(astIdent 0) ($(mkIdent (ctx.A.name ++ labelTypeName ++ act)) $args*) $(astIdent 1))

/-- `∀ ps, ¬ A.tr ath ast0 (B ps) ast1`. -/
def noAbstractStep (ctx : Ctx) (b : ProcedureSpecification) : CommandElabM Term := do
  let (_, bps) ← ctx.A.declarationAllParams b.name b.declarationKind
  let xs := mkVars "_aw" bps.size
  let core ← `(¬ $(← aStep ctx b.name (xs.map (⟨·⟩))))
  if xs.isEmpty then return core else `(∀ $[$xs:ident]*, $core)

def unchangedProj (ctx : Ctx) : CommandElabM Term :=
  pointwiseEq ctx.A.mutableComponents (astIdent 0) (astIdent 1)

/-- The negation of the simulation obligation for the last step, by action `act`. -/
def violation (ctx : Ctx) (act : ProcedureSpecification) (args : Array Ident) : CommandElabM Term := do
  let entry? := ctx.spec.actionMap.find? (·.concrete == act.name)
  let target := (entry?.map (·.target)).getD .any
  match target with
  | .stutter => `(¬ $(← unchangedProj ctx))
  | .any =>
    let noSteps ← ctx.A.actions.mapM (noAbstractStep ctx)
    `(¬ $(← unchangedProj ctx) ∧ $(← repeatedAnd noSteps))
  | .action b ws orStutter =>
    let bProc := (ctx.A.actions.find? (·.name == b)).get!
    let (_, bps) ← ctx.A.declarationAllParams bProc.name bProc.declarationKind
    let mut holes : Array Ident := #[]
    let mut bArgs : Array Term := #[]
    for j in [0:bps.size] do
      let w? := ws[j]?.filter (!·.isOfKind ``Lean.Parser.Term.hole)
      match w? with
      | some w => bArgs := bArgs.push (← withEnumsOpen ctx.C ctx.A ⟨w⟩)
      | none =>
        let x := mkIdent (Name.mkSimple s!"_aw{j}")
        holes := holes.push x
        bArgs := bArgs.push x
    let core ← `(¬ $(← aStep ctx b bArgs))
    let body ← if holes.isEmpty then pure core else `(∀ $[$holes:ident]*, $core)
    let body ← if orStutter then `(¬ $(← unchangedProj ctx) ∧ $body) else pure body
    let binders := (entry?.map (·.binders)).getD #[]
    if binders.isEmpty then return body
    let funBinders : Array (TSyntax `Lean.Parser.Term.funBinder) ← binders.mapM fun b => do
      let b := if b.isOfKind ``Lean.binderIdent then b[0] else b
      if b.isIdent then pure ⟨b⟩ else `(Lean.Parser.Term.funBinder| _)
    `((fun $funBinders* => $body) $args*)

def glue (ctx : Ctx) (ast st : Ident) : CommandElabM Term := do
  if let some rel := ctx.spec.relationFn then
    return ← `($(mkIdent rel) $(ctx.mapArgs)* $thIdent $st $ast)
  let sm ← `($(mkIdent ctx.spec.stateMapFn) $(ctx.mapArgs)* $thIdent $st)
  pointwiseEq ctx.A.mutableComponents ast sm

def glueTheory (ctx : Ctx) : CommandElabM Term := do
  let tm ← `($(mkIdent ctx.spec.theoryMapFn) $(ctx.mapArgs)* $thIdent)
  pointwiseEq ctx.A.immutableComponents athIdent tm

/-- `P th st` for a `safety`/`invariant` clause of `mod`, applied to the
module's own theory and state types (instantiated at `sorts`). The clause's
generated definition is generic in the environment `ρ`/`σ`/`χ`; this picks
the abstract field representation, as `sat trace` does. -/
def clauseApp (mod : Module) (sorts : Array Term) (clause : Name) (thT stT : Term) (th st : Ident) :
    CommandElabM Term := do
  let disp ← `(@$(mkIdent (mod.name ++ fieldAbstractDispatcherName)) $sorts*)
  let rep ← `($(mkIdent (mod.name ++ instAbstractFieldRepresentationName)) $sorts*)
  let lawful ← `($(mkIdent (mod.name ++ instLawfulAbstractFieldRepresentationName)) $sorts*)
  `((open $(mkIdent `Classical):ident in
      $(mkIdent (mod.name ++ clause)) ($(mkIdent environmentTheoryName):ident := $thT)
        ($(mkIdent environmentStateName):ident := $stT) ($(mkIdent fieldConcreteTypeName):ident := $disp)
        ($(mkIdent fieldRepresentationName):ident := $rep)
        ($(mkIdent lawfulFieldRepresentationName):ident := $lawful) $th $st))

def safetyNames (mod : Module) : Array Name :=
  (mod.assertions.filter (·.kind == .safety)).map (·.name)

inductive Obligation where
  | assumptions | initial | step (d : Nat)
  /-- Property transfer for concrete clause `clause` from abstract clauses `hyps`
  (on one arbitrary state); `assumeA` also assumes the abstract assumptions. -/
  | transfer (clause : Name) (hyps : Array Name) (assumeA : Bool)
  /-- Bounded reachability: a `d`-step execution of the concrete model alone
  ending in a state that violates one of `clauses`. -/
  | reach (d : Nat) (clauses : Array Name)
  /-- Does `hyps` (the abstract clauses) rule out the projection of *some*
  concrete state? If not, they say nothing about the concrete model. -/
  | constrains (hyps : Array Name) (assumeA : Bool)
deriving Inhabited, BEq

def Obligation.depth : Obligation → Nat
  | .step d | .reach d _ => d | _ => 0

def Obligation.kind : Obligation → String
  | .assumptions => "assumptions" | .initial => "initial" | .step _ => "step"
  | .transfer .. => "transfer" | .reach .. => "reach" | .constrains .. => "constrains"

instance : ToString Obligation where
  toString
  | .assumptions => "assumptions"
  | .initial => "initial (depth 0)"
  | .step d => s!"step (depth {d})"
  | .transfer c _ _ => s!"transfer of {c}"
  | .reach d cs => s!"reachability of ¬({" ∧ ".intercalate (cs.map toString).toList}) (depth {d})"
  | .constrains hyps _ => s!"whether {hyps.toList} constrain the projection"

/-- Definitions the query mentions that `veil_simp` must unfold (clause predicates). -/
def Obligation.unfold (ctx : Ctx) : Obligation → Array Name
  | .transfer c hyps _ => #[ctx.C.name ++ c] ++ hyps.map (ctx.A.name ++ ·)
  | .reach _ cs => cs.map (ctx.C.name ++ ·)
  | .constrains hyps _ => hyps.map (ctx.A.name ++ ·)
  | _ => #[]

private def safetyFlag (index : Nat) : Ident :=
  mkIdent (Name.mkSimple s!"__inveil_safety_holds_{index}")

/-- The query for one obligation: `∀ …, ¬ (path ∧ violation)`. A proof means
there is no violation; a model is a counterexample. Safety BMC can keep the
truth value of each final-state clause in the solver's model. -/
def mkQuery (ctx : Ctx) (ob : Obligation) (reportClauses : Bool := false) :
    CommandElabM (Term × Array Ident) := do
  let d := ob.depth
  let numStates := match ob with
    | .assumptions => 0 | .transfer .. | .constrains .. => 1 | _ => d + 1
  let numAbstract := match ob with
    | .assumptions | .reach .. => 0 | .initial | .transfer .. | .constrains .. => 1 | .step _ => 2
  let usesAbstractTheory := !(ob matches .reach ..)
  let sts := (Array.range numStates).map stIdent
  let asts := (Array.range numAbstract).map astIdent
  -- The abstract-only sorts are needed only where an abstract state or theory is.
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) :=
    if ob matches .reach .. then ctx.cBinders else ctx.binders
  let mut conj : Array Term := #[← `(($(ctx.cRts)).$(mkIdent `assumptions):ident $thIdent)]
  let hasSteps := d ≥ 1 && !ctx.C.actions.isEmpty
  if hasSteps then
    let tagClass := mkIdent (ctx.C.name ++ Name.toEnumClass actionTagTypeName)
    binders := binders.push (← `(bracketedBinder| ($actionTagType : Type)))
    binders := binders.push (← `(bracketedBinder| ($actionTagEnumInst : $tagClass $actionTagType)))
    for i in [1:d+1] do
      binders := binders.push (← `(bracketedBinder| ($(tagIdent i) : $actionTagType)))
  match ob with
  | .assumptions | .transfer .. | .constrains .. => pure ()
  | _ => conj := conj.push (← `(($(ctx.cRts)).$(mkIdent `init):ident $thIdent $(stIdent 0)))
  -- steps by any concrete action (all of them for `reach`, all but the last for `step`)
  if hasSteps then
    let lastAny := if ob matches .reach .. then d else d - 1
    for i in [1:lastAny+1] do
      let mut disj : Array Term := #[]
      for act in ctx.C.actions do
        let (xs, bs) ← stepParams ctx i act
        binders := binders ++ bs
        disj := disj.push (← stepTr ctx i act xs)
      conj := conj.push (← repeatedOr disj)
  if usesAbstractTheory && !ctx.A.immutableComponents.isEmpty then
    conj := conj.push (← glueTheory ctx)
  match ob with
  | .assumptions =>
    conj := conj.push (← `(¬ ($(ctx.aRts)).$(mkIdent `assumptions):ident $athIdent))
  | .initial =>
    conj := conj.push (← glue ctx (astIdent 0) (stIdent 0))
    conj := conj.push (← `(¬ ($(ctx.aRts)).$(mkIdent `init):ident $athIdent $(astIdent 0)))
  | .step d =>
    conj := conj.push (← glue ctx (astIdent 0) (stIdent (d-1)))
    conj := conj.push (← glue ctx (astIdent 1) (stIdent d))
    let mut disj : Array Term := #[]
    for act in ctx.C.actions do
      let (xs, bs) ← stepParams ctx d act
      binders := binders ++ bs
      disj := disj.push (← `($(← stepTr ctx d act xs) ∧ $(← violation ctx act xs)))
    conj := conj.push (← repeatedOr disj)
  | .transfer c hyps assumeA =>
    conj := conj.push (← glue ctx (astIdent 0) (stIdent 0))
    if assumeA then
      conj := conj.push (← `(($(ctx.aRts)).$(mkIdent `assumptions):ident $athIdent))
    for h in hyps do
      conj := conj.push (← clauseApp ctx.A ctx.aArgs h ctx.aTheoryT ctx.aStateT athIdent (astIdent 0))
    let cSorts : Array Term := ctx.cSorts.map (⟨·⟩)
    conj := conj.push (← `(¬ $(← clauseApp ctx.C cSorts c ctx.cTheoryT ctx.cStateT thIdent (stIdent 0))))
  | .constrains hyps assumeA =>
    conj := conj.push (← glue ctx (astIdent 0) (stIdent 0))
    if assumeA then
      conj := conj.push (← `(($(ctx.aRts)).$(mkIdent `assumptions):ident $athIdent))
    let ps ← hyps.mapM fun h => clauseApp ctx.A ctx.aArgs h ctx.aTheoryT ctx.aStateT athIdent (astIdent 0)
    conj := conj.push (← `(¬ $(← repeatedAnd ps)))
  | .reach d cs =>
    let cSorts : Array Term := ctx.cSorts.map (⟨·⟩)
    let ps ← cs.mapM fun c => clauseApp ctx.C cSorts c ctx.cTheoryT ctx.cStateT thIdent (stIdent d)
    let mut checked := ps
    if reportClauses && cs.size > 1 then
      checked := #[]
      for (property, index) in ps.toList.zipIdx do
        let flag := safetyFlag index
        binders := binders.push (← `(bracketedBinder| ($flag : Bool)))
        let holds ← `($flag = true)
        conj := conj.push (← `($holds ↔ $property))
        checked := checked.push holds
    conj := conj.push (← `(¬ $(← repeatedAnd checked)))
  let body ← repeatedAnd conj
  let stBinders ← if sts.isEmpty then pure #[] else pure #[← `(bracketedBinder| ($[$sts]* : $(ctx.cStateT)))]
  let astBinders ← if asts.isEmpty then pure #[] else pure #[← `(bracketedBinder| ($[$asts]* : $(ctx.aStateT)))]
  binders := binders.push (← `(bracketedBinder| ($thIdent : $(ctx.cTheoryT))))
  if usesAbstractTheory then
    binders := binders.push (← `(bracketedBinder| ($athIdent : $(ctx.aTheoryT))))
  binders := binders ++ stBinders ++ astBinders
  -- Hypotheses whose types still mention a module's `FieldAbstractType` after
  -- `veil_destruct` (it only simplifies the *current* module's dispatcher).
  let fieldHyps : Array Ident :=
    (sts.flatMap fun s => ctx.C.mutableComponents.map fun sc => mkIdent (s.getId ++ sc.name)) ++
    (asts.flatMap fun s => ctx.A.mutableComponents.map fun sc => mkIdent (s.getId ++ sc.name))
  return (← `(∀ $[$binders]*, ¬ $body), fieldHyps)

/-- Time at which the last query finished preprocessing and entered the solver. -/
initialize solverStartRef : IO.Ref Nat ← IO.mkRef 0

/-- Internal: records when a query's preprocessing is done (just before `veil_smt`). -/
elab "symbolic_bmc_mark" : tactic => do solverStartRef.set (← IO.monoMsNow)

/-- A choice `∃ x, Q x` in any context `C` is `Q c` for `c := ε Q` (Hilbert's
choice): the hypothesis `C (∃ x, Q x)` gives a `c` with `C (Q c)`. -/
theorem choice_skolem_hyp {α : Sort _} [ne : Nonempty α] (Q : α → Prop) (C : Prop → Prop)
    (h : C (∃ x, Q x)) : ∃ c, C (Q c) :=
  ⟨Classical.epsilon Q, (propext ⟨Classical.epsilon_spec_aux ne Q, fun q => ⟨_, q⟩⟩ : (∃ x, Q x) = _) ▸ h⟩

/-- `choice_skolem_hyp` for the goal: `C (Q c)` for every `c` proves `C (∃ x, Q x)`. -/
theorem choice_skolem_goal {α : Sort _} [ne : Nonempty α] (Q : α → Prop) (C : Prop → Prop)
    (h : ∀ c, C (Q c)) : C (∃ x, Q x) :=
  (propext ⟨Classical.epsilon_spec_aux ne Q, fun q => ⟨_, q⟩⟩ : (∃ x, Q x) = _) ▸ h (Classical.epsilon Q)

/-- Whether `t` is a function type (not an implication). -/
def isFunctionType (t : Expr) : MetaM Bool := do
  return (← whnfR t).isForall && !(← isProp t)

/-- A function-typed quantifier in `e`, as `∀`/`∃ x : t`: lean-smt would print its
sort with `->`, which cvc5 rejects under the logic lean-smt sets. -/
def functionQuantifier? (e : Expr) : MetaM (Option MessageData) := do
  let found ← IO.mkRef (none : Option MessageData)
  Meta.forEachExpr e fun sub => do
    if (← found.get).isSome then return
    if let .forallE n t _ _ := sub then
      if ← isFunctionType t then found.set (some m!"∀ {n} : {t}")
    if sub.isAppOfArity ``Exists 2 then
      let t := sub.getArg! 0
      if ← isFunctionType t then
        let n := match sub.getArg! 1 with | .lam n .. => n | _ => `_
        found.set (some m!"∃ {n} : {t}")
  found.get

/-- Whether `e` may have a function-typed `∀`/`∃` (syntactically: a binder whose
type is a `∀`, an implication too; it does not unfold definitions). -/
def mayQuantifyFunctions (e : Expr) : Bool :=
  (e.find? fun sub => match sub with
    | .forallE _ t _ _ => t.isForall
    | _ => sub.isAppOfArity ``Exists 2 && (sub.getArg! 0).isForall).isSome

/-- The first `∃ x, Q x` of `e` with no loose bound variables at a position of
polarity `want` (`true`: positive), reached through `∧`, `∨`, `¬`, `→` and the
branches of a `Prop`-valued `if`, that quantifies over a function or has such a
quantifier inside it (`skip`: occurrences not to take); with `e` with it replaced
by `p`. -/
partial def findChoice (skip : Array Expr) (want : Bool) (p : Expr) (e : Expr) (pos : Bool) :
    MetaM (Option (Expr × Expr)) := do
  if e.hasLooseBVars then return none
  let sub (a : Expr) (pos : Bool) (k : Expr → Expr) : MetaM (Option (Expr × Expr)) := do
    return (← findChoice skip want p a pos).map fun (o, a') => (o, k a')
  match e with
  | .app (.app (.const ``And _) a) b =>
    if let some r ← sub a pos (mkAnd · b) then return r
    sub b pos (mkAnd a ·)
  | .app (.app (.const ``Or _) a) b =>
    if let some r ← sub a pos (mkOr · b) then return r
    sub b pos (mkOr a ·)
  | .app (.const ``Not _) a => sub a (!pos) mkNot
  | .forallE n a b bi =>
    if b.hasLooseBVars || !(← isProp a) then return none
    if let some r ← sub a (!pos) (fun a' => .forallE n a' b bi) then return r
    sub b pos (fun b' => .forallE n a b' bi)
  | _ =>
    if e.isAppOfArity ``ite 5 && (e.getArg! 0).isProp then
      let args := e.getAppArgs
      if let some r ← sub args[3]! pos (fun a' => mkAppN e.getAppFn (args.set! 3 a')) then return r
      return ← sub args[4]! pos (fun b' => mkAppN e.getAppFn (args.set! 4 b'))
    if e.isAppOfArity ``Exists 2 && pos == want && !skip.contains e && mayQuantifyFunctions e then
      return some (e, p)
    return none

/-- A `Nonempty α` instance: a synthesized one, or one from a local `x : α` (an
uninterpreted sort has no instance, but a state field of that sort is one). -/
def nonemptyOf? (α : Expr) : MetaM (Option Expr) := do
  if let some i ← synthInstance? (← mkAppM ``Nonempty #[α]) then return some i
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && decl.type == α then
      return some (← mkAppOptM ``Nonempty.intro #[α, decl.toExpr])
  return none

/-- Internal: makes the function-typed nondeterministic choices of the goal
(`let f : node → Bool :| …` is an `∃ f` in each step's `tr`) free variables,
which SMT takes as uninterpreted functions: each `∃ x, Q x` the query asserts
(a positive position in a hypothesis, a negative one in the goal) that
quantifies over a function or has such a quantifier inside it becomes `Q c` for
a new `c` (`choice_skolem_hyp`/`_goal`). Unlike hoisting the choices to the
front with Veil's `existsQuantifierSimp` (a nested `simp` with its default step
limit, which a few steps of a large model exceed), it does not rewrite the
rest of the query, and it reaches choices under a disjunction (the steps'
actions) or an `if`. A model of the result is one of the query: in those
positions `Q c` implies the choice. -/
elab "symbolic_bmc_skolemize_choices" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let mut skip : Array Expr := #[]
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    let step? ← g.withContext do
      -- the goal (negative positions), then each `Prop` hypothesis (positive ones)
      let mut places : Array (Option FVarId × Expr) := #[(none, ← instantiateMVars (← g.getType))]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ← isProp ty then places := places.push (some decl.fvarId, ty)
      for (h?, ty) in places do
        let found ← withLocalDeclD `p (.sort 0) fun p => do
          let some (occ, ty') ← findChoice skip h?.isSome p ty true | return none
          return some (occ, ← mkLambdaFVars #[p] ty')
        if let some (occ, motive) := found then return some (h?, occ, motive)
      return none
    let some (h?, occ, motive) := step? | break
    let α := occ.getArg! 0
    let Q := occ.getArg! 1
    let n := match Q with | .lam n .. => n | _ => `c
    -- (`motive` is type correct: `findChoice` replaces no term another depends on.)
    let done? ← g.withContext <| observing? do
      let some ne ← nonemptyOf? α | throwError "no Nonempty instance"
      let body (c : Expr) : Expr := motive.beta #[Q.beta #[c]]
      match h? with
      | some h =>
        let pf ← mkAppOptM ``choice_skolem_hyp #[α, ne, Q, motive, mkFVar h]
        let ty ← mkAppM ``Exists #[← withLocalDeclD n α fun c => mkLambdaFVars #[c] (body c)]
        let (hx, g') ← (← g.assert `choice ty pf).intro1P
        let #[s] ← g'.cases hx #[{ varNames := [n, (← h.getUserName)] }] | throwError "cases"
        s.mvarId.tryClear h
      | none =>
        let ty ← withLocalDeclD n α fun c => mkForallFVars #[c] (body c)
        let g' ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
        g.assign (← mkAppOptM ``choice_skolem_goal #[α, ne, Q, motive, g'])
        return (← g'.mvarId!.intro1P).2
    match done? with
    | some g' => g := g'
    | none => skip := skip.push occ
  Lean.Elab.Tactic.replaceMainGoal [g]

/-- Internal: fails, before the solver is called, when a function-typed
quantifier is left in the goal or a hypothesis (a choice that
`symbolic_bmc_skolemize_choices` could not reach, such as one under a `∀`), so
the query reports that instead of the solver's parse error. -/
elab "symbolic_bmc_first_order" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut props : Array Expr := #[← instantiateMVars (← Lean.Elab.Tactic.getMainTarget)]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ← isProp ty then props := props.push ty
  for p in props do
    if !mayQuantifyFunctions p then continue
    if let some q ← functionQuantifier? p then
      throwError "a function-typed choice could not be eliminated: `{q}` is left in the query, \
        and SMT takes no quantifier over functions"

/-- The SMT API uses seconds, while refinement deadlines use epoch milliseconds.
Recheck before *each* solver attempt, after preprocessing and FMF fallback. -/
initialize solverDeadlineLimited : IO.Ref Bool ← IO.mkRef false
initialize solverDeadlineExhausted : IO.Ref Bool ← IO.mkRef false

elab "symbolic_refinement_smt" : tactic => do
  let opts ← getOptions
  let deadline := Native.refinement.deadline.get opts
  if deadline == 0 then
    Lean.Elab.Tactic.evalTactic (← `(tactic| veil_smt))
  else
    let now ← Std.Time.Timestamp.now
    let seconds := (deadline - now.toMillisecondsSinceUnixEpoch.val.toNat) / 1000
    if seconds == 0 then
      solverDeadlineExhausted.set true
      throwError "check deadline exhausted"
    let configured := veil.smt.timeout.get opts
    let limited := configured == 0 || seconds < configured
    solverDeadlineLimited.set limited
    let timeout := if limited then seconds else configured
    withOptions (veil.smt.timeout.set · timeout) <|
      Lean.Elab.Tactic.evalTactic (← `(tactic| veil_smt))

private def timeoutReason (reason : String) : Bool :=
  let lower := reason.toLower
  (lower.splitOn "timeout").length > 1 || (lower.splitOn "time limit").length > 1

/-- Lean-SMT cannot translate a `decide p` that is left in a Boolean position
after Veil's `smtSimp` (it fails with "incorrect number of universe levels
DecidableEq" or "cannot translate Type"; Veil's own `sat/unsat trace` fails the
same way, e.g. on `todo p Q := decide (pc Q ≠ Boot ∧ Q ≠ p)`). An `if` on the
proposition translates fine, so the last preprocessing step rewrites with this. -/
theorem decide_eq_ite (p : Prop) [Decidable p] : decide p = (if p then true else false) := by
  by_cases h : p <;> simp [h]

/-! An abstract sort ordered by Veil's `TotalOrder` (`instantiate tot : TotalOrder round`) is
instantiated by a concrete numeric type in a transfer (`sorts round := Nat`). Its `le` is then
`TotalOrder.le` at a concrete instance, which lean-smt cannot translate ("cannot translate Type");
`smtSimp` rewrites it to the numeric order. Veil has no `Int` instance, so one is given here. -/

instance totalOrderInt : TotalOrder Int where
  le := (· ≤ ·)
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total

@[smtSimp] theorem total_order_nat_le (a b : Nat) : TotalOrder.le a b = (a ≤ b) := rfl

@[smtSimp] theorem total_order_int_le (a b : Int) : TotalOrder.le a b = (a ≤ b) := rfl

/-- How to use cvc5's finite model finding: `auto` first tries without it (much
faster at refuting, i.e. at the common `unsat` case) and, if that is
inconclusive, retries with it (needed to *find* models of quantified queries). -/
inductive FmfMode where
  | auto | on | off
deriving Inhabited, BEq

/-- `veil_bmc`, with the field-type simplification done for *both* modules
(Veil's `veil_bmc` resolves `FieldAbstractType` in the current namespace only). -/
def mkTactic (ctx : Ctx) (fieldHyps : Array Ident) (fmf : FmfMode := .auto)
    (extraUnfold : Array Name := #[]) : CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) := do
  let disp : Array Ident := #[ctx.C.name, ctx.A.name].flatMap fun m =>
    #[mkIdent (m ++ fieldAbstractDispatcherName), mkIdent (fieldLabelToDomainName (m ++ stateName)),
      mkIdent (fieldLabelToCodomainName (m ++ stateName))]
  let inst := mkIdent `instances
  let ms := mkIdent `maxSteps
  let msVal := Syntax.mkNumLit "10000000"
  -- A module's own check (`#safety_bmc`) has no maps.
  let maps := (#[ctx.spec.stateMapFn, ctx.spec.theoryMapFn] ++ ctx.spec.relationFn.toArray).filter (!·.isAnonymous)
  let unfold := #[mkIdent `nextSimp] ++ (maps ++ ctx.spec.unfold ++ extraUnfold).map mkIdent
  -- One-point rule for nondeterministic (`:= *`) assignments: a negated abstract
  -- `init`/`tr` is `¬ ∃ choices, ⟨…choices…⟩ = ast`, which would become a
  -- higher-order `∀` (functions as SMT values). With `ast` destructured, `mk.injEq`
  -- turns it into `choice = ast.field` conjuncts, and the `exists_eq_*` lemmas
  -- substitute the choices away while they are still existentials.
  let env ← getEnv
  let injEqs := (#[ctx.C.name, ctx.A.name].flatMap fun m =>
      #[m ++ stateName ++ `mk ++ `injEq, m ++ theoryName ++ `mk ++ `injEq]).filter env.contains
  let onePoint := injEqs.map mkIdent ++ #[``exists_eq_left, ``exists_eq_right, ``exists_eq_left',
    ``exists_eq_right', ``exists_and_left, ``exists_and_right, ``exists_eq_right_right,
    ``exists_eq_right_right', ``exists_const, ``and_assoc].map mkIdent
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| veil_simp +$inst ($ms:ident := $msVal) only [$[$unfold:ident],*]),
    ← `(tactic| veil_intros),
    ← `(tactic| veil_destruct)]
  for h in fieldHyps do
    tacs := tacs.push (← `(tactic| try dsimp +$inst only [$[$disp:ident],*] at $h:ident))
  tacs := tacs ++ #[
    ← `(tactic| try veil_simp +$inst ($ms:ident := $msVal) only [$[$onePoint:ident],*]),
    -- Function-typed choices, as free variables.
    ← `(tactic| symbolic_bmc_skolemize_choices),
    -- What higher-order quantification is left (usually none: then this does
    -- nothing). `veil_bmc` runs it before `veil_intros`, where the `∀ (sort : Type)`
    -- binders count as higher-order quantification and send the whole goal
    -- through a nested `simp` with the default step limit (which deep queries
    -- exceed). After the intros it only sees the body.
    ← `(tactic| try veil_simp +$inst ($ms:ident := $msVal) only [↓ $(mkIdent ``Veil.existsQuantifierSimpGuarded):ident]),
    ← `(tactic| veil_intros),
    ← `(tactic| veil_destruct)]
  let dsimpAll := #[mkIdent ``Inhabited.default] ++ disp
  tacs := tacs ++ #[
    ← `(tactic| try dsimp +$inst only [$[$dsimpAll:ident],*]),
    ← `(tactic| veil_simp +$inst ($ms:ident := $msVal) only [$(mkIdent `smtSimp):ident]),
    ← `(tactic| try dsimp +$inst only [$[$dsimpAll:ident],*]),
    ← `(tactic| try veil_simp only [$(mkIdent ``decide_eq_ite):ident]),
    ← `(tactic| symbolic_bmc_first_order),
    ← `(tactic| symbolic_bmc_mark)]
  let fmfOpt := mkIdent `veil.smt.finiteModelFind
  let withFmf ← `(tactic| set_option $fmfOpt:ident true in symbolic_refinement_smt)
  let withoutFmf ← `(tactic| set_option $fmfOpt:ident false in symbolic_refinement_smt)
  tacs := tacs.push <| ← match fmf with
    | .on => pure withFmf
    | .off => pure withoutFmf
    | .auto => `(tactic| first | $withoutFmf:tactic | $withFmf:tactic)
  `(tacticSeq| $tacs*)

/-! ## Running a query -/


inductive Outcome where
  | unsat
  | sat (model : Option Smt.Model)
  | unknown (reason : String)
  | error (msg : String)
deriving Inhabited

def Outcome.status : Outcome → String
  | .unsat => "unsat" | .sat _ => "sat" | .unknown _ => "unknown" | .error _ => "error"

/-- Elaborate the query against `by tac` synchronously and collect what the
`smt` call reported through Lean-SMT's async channel (as Veil's dischargers do). -/
def runQuery (stmt : Term) (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) (queryName : Name)
    (timeout : Nat) (k : Smt.Model → TermElabM Json) : CommandElabM (Outcome × Option Json × Nat × Nat) := do
  let opts := (veil.smt.trust.set (← getOptions) true) |> (veil.smt.timeout.set · timeout)
  withScope (fun sc => { sc with opts }) <| liftTermElabM <| withoutModifyingEnv do
    let ch ← Std.CloseableChannel.new
    let _ ← Smt.initAsyncState queryName (some ch)
    let start ← IO.monoMsNow
    solverStartRef.set 0
    solverDeadlineLimited.set false
    solverDeadlineExhausted.set false
    let msgsBefore := (← Core.getMessageLog).toList.length
    -- A query that runs out of heartbeats (a runtime exception, which `try`
    -- does not catch) is that query's answer, not the end of the command.
    let ex? ← tryCatchRuntimeEx (do
        let ty ← elabType stmt
        synthesizeSyntheticMVarsNoPostponing
        let ty ← instantiateMVars ty
        let _ ← withSynthesize (postpone := .no) <| withoutErrToSorry <|
          elabTermEnsuringType (← `(by $tac)) ty
        pure none)
      fun ex => do
        if ex.isInterrupt then throw ex
        pure (some ex)
    let stop ← IO.monoMsNow
    let time := stop - start
    let mark ← solverStartRef.get
    let solverTime := if mark ≥ start then stop - mark else 0
    -- An error that was logged rather than thrown still invalidates the query.
    let newErrors := ((← Core.getMessageLog).toList.drop msgsBefore).filter (·.severity == .error)
    let ex? ← match ex?, newErrors with
      | none, m :: _ => pure (some (Exception.error .missing m.data))
      | ex?, _ => pure ex?
    let outputs ← collectSmtOutputs ch queryName
    -- With the two-attempt strategy (see `mkTactic`) the *last* solver answer
    -- is the verdict.
    let exMsg ← ex?.mapM (·.toMessageData.toString)
    let last? : Option Smt.AsyncOutput := outputs.back?.map (·.2)
    let outcome ← match last? with
      | some (.result (.sat m)) => pure (Outcome.sat m)
      | some (.result (.unknown r)) => pure (.unknown r)
      | some (.result (.unsat ..)) => pure <| match exMsg with
        | none => .unsat
        | some msg => .error msg
      | some (.exception ex) => do
        match ← unknownReasonFromException? ex with
        | some r => pure (.unknown r)
        | none => pure (.error (← ex.toMessageData.toString))
      | some _ => pure (.error "unexpected solver output")
      | none => match ex? with
        -- No solver call and no failure: the goal was closed while preprocessing.
        | none => pure .unsat
        | some ex => do
          match ← unknownReasonFromException? ex with
          | some r => pure (.unknown r)
          | none => pure (if ex.isRuntime then .unknown (exMsg.getD "") else .error (exMsg.getD ""))
    let exhausted ← solverDeadlineExhausted.get
    let limited ← solverDeadlineLimited.get
    let outcome := match outcome with
      | .unknown reason => if exhausted || (limited && timeoutReason reason) then
          .unknown "check deadline exhausted" else outcome
      | .error _ => if exhausted then .unknown "check deadline exhausted" else outcome
      | _ => outcome
    let json? ← match outcome with
      | .sat (some m) => (try some <$> k m catch ex => do
          pure (some (Json.mkObj [("extraction_error", Json.str (← ex.toMessageData.toString))])))
      | _ => pure none
    return (outcome, json?, time, solverTime)

/-! ## Counterexamples -/

private def fieldsWithPrefix (model : Smt.Model) (pfx : String) : IO (Std.HashMap Name Expr) := do
  let mut m := {}
  for (nameExpr, valueExpr) in model.values do
    if let some (.str (.str .anonymous p) f) ← getExprName model.ctx nameExpr then
      if p == pfx then m := m.insert (Name.mkSimple f) valueExpr
  return m

/-- Concrete trace (via Veil's `buildTraceFromModel`) plus the abstract
theory and projected states read from the `ath`/`ast*` variables. -/
def extractCex (ctx : Ctx) (ob : Obligation) (model : Smt.Model) : TermElabM Json := do
  let d := ob.depth
  -- The `ToJson`/field-representation instances of a module's state are
  -- `scoped`, so evaluate each side with its own module's scope activated.
  let tj ← withoutModifyingEnv do
    activateScoped ctx.C.name
    resetSynthInstanceCache
    let vt ← buildTraceFromModel model ctx.C d
    unsafe vt.toJson
  let states := tj.getObjValD "states"
  let firstState := match states with
    | .arr a => (a[0]?.map (·.getObjValD "fields")).getD Json.null
    | _ => Json.null
  let isSingleState := ob matches .transfer .. || ob matches .constrains ..
  let traceJ := Json.mkObj <| [("instantiation", tj.getObjValD "instantiation"),
    ("theory", tj.getObjValD "theory"),
    -- a transfer counterexample is one arbitrary (not necessarily reachable) state
    ("states", if ob == .assumptions || isSingleState then Json.arr #[] else states)] ++
    (if isSingleState then [("state", firstState)] else []) ++ [
    -- other model values, e.g. the `Inhabited` default element a witness used
    ("other", match tj.getObjValD "extraVals" with
      | .obj kvs => Json.mkObj <| kvs.toList.filter fun (k, _) =>
          !(k.startsWith "ast" || k.startsWith "ath" || k.startsWith "__veil_tag" ||
            (k.splitOn "_Enum.").length > 1)
      | _ => Json.mkObj [])]
  if ob matches .reach .. then return Json.mkObj [("concrete", traceJ)]
  -- abstract side
  let sortMap ← parseSortsFromModel model
  let (cSortArgs, enumAdapts) ← resolveSortArgsAndEnumAdapts model ctx.C sortMap
  let cByName : Std.HashMap Name Expr := Std.HashMap.ofList
    ((ctx.C.sortParams.map (·.1.name)).toList.zip cSortArgs.toList)
  -- Abstract-only enums are resolved as `A`'s own sorts (`phase_Enum.<ctor>` in the model).
  let (aOwnArgs, aEnumAdapts) ← resolveSortArgsAndEnumAdapts model ctx.A sortMap
  let enumAdapts := enumAdapts ++ aEnumAdapts
  let aSortArgs? : Option (Array Expr) := (ctx.A.sortParams.zip aOwnArgs).mapM fun ((p, _), own) =>
    match ctx.spec.sortMap.find? (·.1 == p.name) with
    | some (_, t) => if t.isIdent then cByName[t.getId]? else none
    | none => some own
  let some aSortArgs := aSortArgs?
    | return Json.mkObj [("concrete", traceJ)]
  withoutModifyingEnv do
  activateScoped ctx.A.name
  resetSynthInstanceCache
  let aDisp ← mkAppM (ctx.A.name ++ fieldAbstractDispatcherName) aSortArgs
  let aStateT ← mkAppM (ctx.A.name ++ stateName) #[aDisp]
  let aTheoryT ← mkAppOptM (ctx.A.name ++ theoryName) (aSortArgs.map some)
  let athE ← buildTheoryExpr ctx.A aSortArgs (← fieldsWithPrefix model "ath") enumAdapts
  let mut fields : Array (String × Json) := #[("concrete", traceJ),
    ("abstract_theory", ← unsafe evalExprToDisplay aTheoryT athE)]
  let abstractStates := match ob with
    | .assumptions => #[]
    | .initial => #[("projected_initial", "ast0")]
    | .step _ => #[("projected_pre", "ast0"), ("projected_post", "ast1")]
    | .transfer .. | .constrains .. => #[("projected_state", "ast0")]
    | .reach .. => #[]
  for (key, pfx) in abstractStates do
    let e ← buildStateExpr ctx.A aSortArgs (← fieldsWithPrefix model pfx) enumAdapts
    fields := fields.push (key, ← unsafe evalExprToDisplay aStateT e)
  return Json.mkObj fields.toList

/-! ## Reporting -/

/-- A state, theory or other values, one `key = value` line per field, as traces show them. -/
private def fmtFields (j : Json) (ind : String) : String := ValueDisplay.formatFields j ind

/-- The action of the last step: the constructor of its label, as the trace shows it. -/
private def lastActionName? (j : Json) : Option String := do
  let .arr states := (j.getObjValD "concrete").getObjValD "states" | none
  let last ← states.back?
  let (_, name, _) ← ValueDisplay.ctor? (last.getObjValD "transition")
  return name

def describeExpectation (ctx : Ctx) (ob : Obligation) (cex : Json) : String :=
  match ob with
  | .assumptions => s!"the abstract assumptions of {ctx.A.name} fail under theory_map"
  | .initial => s!"the projection of a concrete initial state is not an initial state of {ctx.A.name}"
  | .transfer c hyps _ => s!"a state whose projection satisfies {hyps.toList} violates {c}"
  | .reach d cs => s!"an execution of {d} step(s) reaches a state violating one of {cs.toList}"
  | .constrains hyps _ => s!"some projected state violates {hyps.toList}"
  | .step _ =>
    match lastActionName? cex with
    | none => "the last concrete step has no matching abstract step"
    | some a =>
      let tgt := ((ctx.spec.actionMap.find? (·.concrete.toString == a)).map (·.target)).getD .any
      match tgt with
      | .stutter => s!"concrete action {a} is mapped to stutter, but it changes the projection"
      | .any => s!"concrete action {a} (mapped to any) changes the projection, \
          and no abstract step of {ctx.A.name} matches"
      | .action b ws orStutter =>
        let mapped := if orStutter then s!"{b} | stutter" else toString b
        let changes := if orStutter then ", and the step changes the projection" else ""
        if ws.isEmpty then s!"concrete action {a} is mapped to {mapped}, but no {b} step (for any parameters) \
          goes from the projected pre-state to the projected post-state{changes}"
        else s!"concrete action {a} is mapped to {mapped} with the given witnesses, but that {b} step \
          does not go from the projected pre-state to the projected post-state{changes}"

def formatCex (cex : Json) : String := Id.run do
  let concrete := cex.getObjValD "concrete"
  let mut r := toString (Veil.TraceDisplay.formatTrace concrete).trimAsciiEnd
  if (concrete.getObjValD "state") != .null then
    r := r ++ s!"\n  Concrete state:\n{fmtFields (concrete.getObjValD "state") "    "}"
  if let .obj kvs := concrete.getObjValD "other" then
    unless kvs.isEmpty do r := r ++ s!"\n  Other values:\n{fmtFields (.obj kvs) "    "}"
  let abstractTheory := cex.getObjValD "abstract_theory"
  if let some fields := ValueDisplay.fields? abstractTheory then
    unless fields.isEmpty do r := r ++ s!"\n  Abstract theory (theory_map):\n{fmtFields abstractTheory "    "}"
  for (key, title) in #[("projected_initial", "Projected initial state"),
      ("projected_pre", "Projected pre-state (abstract)"),
      ("projected_post", "Projected post-state (abstract)"),
      ("projected_state", "Projected state (abstract)")] do
    let j := cex.getObjValD key
    if j != .null then r := r ++ s!"\n  {title}:\n{fmtFields j "    "}"
  if let .str e := cex.getObjValD "extraction_error" then
    r := r ++ s!"\n  (could not extract the counterexample: {e})"
  return r

/-! ## The check command -/

/-- `(fmf := auto | on | off)`; `true`/`false` mean `on`/`off`. -/
private def parseFmf (v : Syntax) : CommandElabM FmfMode :=
  match v with
  | `(true) | `(on) => pure .on
  | `(false) | `(off) => pure .off
  | `(auto) => pure .auto
  | _ => throwErrorAt v "expected `auto`, `on` or `off`"

/-- Run one obligation's query (logging it first with `show_queries`). -/
def runObligation (ctx : Ctx) (ob : Obligation) (fmf : FmfMode) (timeout : Nat) (showQueries : Bool)
    (ref : Syntax) : CommandElabM (Outcome × Option Json × Nat × Nat) := do
  let deadline := Native.refinement.deadline.get (← getOptions)
  if deadline != 0 then
    let now ← Std.Time.Timestamp.now
    if deadline - now.toMillisecondsSinceUnixEpoch.val.toNat < 1000 then
      return (.unknown "check deadline exhausted", none, 0, 0)
  let (stmt, hyps) ← mkQuery ctx ob
  let tac ← mkTactic ctx hyps fmf (ob.unfold ctx)
  let suffix := match ob with
    | .transfer c .. => s!"transfer_{c}"
    | .reach d cs => s!"reach_{"_".intercalate (cs.map toString).toList}_{d}"
    | .constrains .. => "constrains"
    | _ => s!"bmc_{ob.kind}_{ob.depth}"
  let qname := ctx.spec.name ++ Name.mkSimple suffix
  if showQueries then
    let thm ← `(command| theorem $(mkIdent qname) : $stmt := by $tac)
    logInfoAt ref m!"{ob} query:\n{← liftCoreM <| PrettyPrinter.ppCommand thm}"
  runQuery stmt tac qname timeout (extractCex ctx ob)

inductive Expect where
  | holds | unknown | violation (ob : Obligation)

/-- `holds`, `unknown`, `violation initial`, `violation assumptions`, `violation <d>`. -/
private def parseExpect (stx : Syntax) : CommandElabM Expect := do
  match stx with
  | `(holds) => return .holds
  | `(unknown) => return .unknown
  | `(violation initial) => return .violation .initial
  | `(violation assumptions) => return .violation .assumptions
  | `(violation $n:num) => return .violation (if n.getNat == 0 then .initial else .step n.getNat)
  | _ => throwErrorAt stx "expected `holds`, `unknown`, or `violation (initial | assumptions | <depth>)`"

@[command_elab checkRefinementBmcCmd]
def elabCheckRefinementBmc : CommandElab := fun stx => do
  let spec ← lookupSpec ⟨stx[1]⟩
  if spec.relationFn.isSome then throwError "relational refinement uses bfs/walk; symbolic relations support transfer only"
  let mut depth := 4
  let mut timeout := veil.smt.timeout.get (← getOptions)
  let mut expect? : Option Expect := none
  let mut showQueries := false
  let mut fmf := FmfMode.auto
  for (o, k, v) in optEntries ``symRefOpt stx[2] do
    match k with
    | "depth" => depth := v.isNatLit?.getD depth
    | "timeout" => timeout := v.isNatLit?.getD timeout
    | "expect" => expect? := some (← parseExpect v)
    | "show_queries" => showQueries := isTrueOpt v
    | "fmf" => fmf ← parseFmf v
    | _ => throwErrorAt o "unknown option {k}; expected depth, timeout, fmf, expect or show_queries"
  let ctx ← mkCtx spec
  let mut obligations : Array Obligation := #[]
  if !ctx.A.assumptions.isEmpty then obligations := obligations.push .assumptions
  obligations := obligations.push .initial
  for d in [1:depth+1] do obligations := obligations.push (.step d)
  let mut perDepth : Array Json := #[]
  let mut totalTime := 0
  let mut totalSolver := 0
  let mut final : Option (Obligation × Outcome × Option Json) := none
  let mut lines : Array String := #[]
  for ob in obligations do
    let (outcome, cex?, time, solverTime) ← runObligation ctx ob fmf timeout showQueries stx
    totalTime := totalTime + time
    totalSolver := totalSolver + solverTime
    let entry := Json.mkObj ([("obligation", Json.str ob.kind), ("depth", toJson ob.depth),
      ("status", Json.str outcome.status), ("time_ms", toJson time),
      ("solver_time_ms", toJson solverTime)] ++
      (match outcome with
       | .unknown r | .error r => [("reason", Json.str r)]
       | _ => []))
    perDepth := perDepth.push entry
    lines := lines.push s!"  {ob}: {outcome.status} ({time} ms, of which solver {solverTime} ms)"
    match outcome with
    | .unsat => pure ()
    | _ => final := some (ob, outcome, cex?); break
  -- The largest `d` such that the theory, initial and step obligations up to
  -- `d` were all refuted (`none` if the theory or initial obligation was not).
  let lastOk : Option Nat := match final with
    | none => some depth
    | some (ob, _, _) => match ob with
      | .step d => some (d - 1)
      | _ => none
  let checkedMsg := match lastOk with
    | some d => s!"no violation up to depth {d}"
    | none => "nothing was established"
  let base : List (String × Json) := [("kind", Json.str "refinement_bmc"), ("refinement", toJson spec.name),
    ("concrete", toJson spec.concrete), ("abstract", toJson spec.abstract), ("mode", Json.str "bmc"),
    ("depth_bound", toJson depth), ("per_depth", Json.arr perDepth), ("time_ms", toJson totalTime), ("solver_time_ms", toJson totalSolver)]
  let summary := "\n".intercalate lines.toList
  let (json, msg, isViolation, isSuccess) ← match final with
    | none =>
      pure (Json.mkObj (("result", Json.str "no_violation_found") :: ("depth_checked", toJson depth) :: base),
        m!"✅ No refinement violation of {spec.concrete} ⊑ {spec.abstract} up to depth {depth} \
          (all sizes of the uninterpreted sorts)\n{summary}", false, true)
    | some (ob, .sat _, cex?) =>
      let cex := cex?.getD (Json.mkObj [])
      let what := describeExpectation ctx ob cex
      let traceJson := if cex == Json.mkObj [] then Json.null else cex
      pure (Json.mkObj ([("result", Json.str "refinement_violation"), ("depth_checked", toJson lastOk),
          ("obligation", Json.str ob.kind), ("depth", toJson ob.depth), ("explanation", Json.str what),
          ("trace", traceJson)] ++ base),
        m!"❌ Refinement violation ({ob}): {what}\n{formatCex cex}\n{summary}", true, false)
    | some (ob, outcome, _) =>
      let reason := match outcome with | .unknown r | .error r => r | _ => ""
      let cut := reason == "check deadline exhausted"
      let failed := outcome.status == "error"
      pure (Json.mkObj ([("result", Json.str (if cut then "budget_exhausted" else if failed then "error" else "unknown")),
          ("error", if failed then toJson reason else Json.null),
          ("depth_checked", toJson lastOk),
          ("obligation", Json.str ob.kind), ("depth", toJson ob.depth),
          ("status", Json.str outcome.status), ("reason", Json.str reason)] ++ base),
        m!"⚠️ Inconclusive: the solver returned {outcome.status} for {ob} \
          ({checkedMsg}); this is NOT a proof of refinement.\n  {reason}\n{summary}",
        false, false)
  IO.println json.compress
  Result.publish (Result.refinement.resultKey.get (← getOptions)) json
  match expect? with
  | none =>
    if isSuccess then logInfoAt stx msg
    else if isViolation && !veil.violationIsError.get (← getOptions) then logInfoAt stx msg
    else logErrorAt stx msg
  | some e =>
    let ok := match e, final with
      | .holds, none => true
      | .unknown, some (_, .unknown _, _) | .unknown, some (_, .error _, _) => true
      | .violation ob, some (ob', .sat _, _) => ob == ob'
      | _, _ => false
    if ok then logInfoAt stx m!"(expected) {msg}"
    else logErrorAt stx m!"unexpected result (see `expect`):\n{msg}"

/-! ## Property transfer

Even with `C ⊑ A` (refinement) and `A ⊨ □P_A`, the concrete model only satisfies
`□P_C` if the abstract safety clauses imply the concrete ones through the
projection:

  `T : ∀ th s, C.assumptions th → P_A (theory_map th) (state_map th s) → P_C th s`

`T` is a single-state validity check (no transitions, no invariants), so it is
exact rather than bounded. It is also the only one of the three checks that
rejects a vacuous abstraction: a one-state `A` with a constant `state_map`
refines anything, but cannot imply a non-trivial `P_C`. -/

inductive TransferExpect where
  | transfers
  /-- `does_not_transfer`, with exactly these clauses violated by reachable states. -/
  | fails (clauses : Array Name)
  /-- `needs_concrete_invariant`, with exactly these clauses failing, all on unreachable states. -/
  | needsInvariant (clauses : Array Name)

/-- `transfers`, `needs_concrete_invariant [c₁, …]` or `fails [c₁, …]`. -/
private def parseTransferExpect (stx : Syntax) : CommandElabM TransferExpect := do
  match stx with
  | `(transfers) => return .transfers
  | `(fails [$cs,*]) => return .fails (cs.getElems.map (·.raw.getId))
  | `(needs_concrete_invariant [$cs,*]) => return .needsInvariant (cs.getElems.map (·.raw.getId))
  | _ => throwErrorAt stx "expected `transfers`, `needs_concrete_invariant [clause, …]` or `fails [clause, …]`"

private def outcomeReason : Outcome → String
  | .unknown r | .error r => r
  | _ => ""

private def indentLines (s : String) (ind : String) : String :=
  "\n".intercalate (s.splitOn "\n" |>.map (ind ++ ·))

@[command_elab checkRefinementTransferCmd]
def elabCheckRefinementTransfer : CommandElab := fun stx => do
  let spec ← lookupSpec ⟨stx[1]⟩
  let mut timeout := veil.smt.timeout.get (← getOptions)
  let mut expect? : Option TransferExpect := none
  let mut showQueries := false
  let mut fmf := FmfMode.auto
  let mut classifyDepth := 4
  for (o, k, v) in optEntries ``symRefOpt stx[2] do
    match k with
    | "timeout" => timeout := v.isNatLit?.getD timeout
    | "classify_depth" => classifyDepth := v.isNatLit?.getD classifyDepth
    | "expect" => expect? := some (← parseTransferExpect v)
    | "show_queries" => showQueries := isTrueOpt v
    | "fmf" => fmf ← parseFmf v
    | _ => throwErrorAt o "unknown option {k}; expected timeout, fmf, classify_depth, expect or show_queries"
  let ctx ← mkCtx spec
  let cClauses := safetyNames ctx.C
  let aClauses := safetyNames ctx.A
  let mut totalTime := 0
  let mut totalSolver := 0
  let mut lines : Array String := #[]
  -- 1. The abstract assumptions may be assumed only once they are discharged.
  let mut assumeA := false
  let mut assumptionsJson := Json.mkObj [("status", "none"), ("assumed", false)]
  if !ctx.A.assumptions.isEmpty then
    let (o, cex?, t, st) ← runObligation ctx .assumptions fmf timeout showQueries stx
    totalTime := totalTime + t
    totalSolver := totalSolver + st
    match o with
    | .unsat =>
      assumeA := true
      assumptionsJson := Json.mkObj [("status", "valid"), ("assumed", true), ("time_ms", toJson t)]
      lines := lines.push s!"  The abstract assumptions hold under theory_map ({t} ms), so they are assumed."
    | .sat _ =>
      assumptionsJson := Json.mkObj [("status", "violated"), ("assumed", false), ("time_ms", toJson t),
        ("counterexample", cex?.getD Json.null)]
      lines := lines.push s!"  ⚠️ The abstract assumptions of {ctx.A.name} FAIL under theory_map, so they are \
        not assumed:\n{formatCex (cex?.getD (Json.mkObj []))}"
    | _ =>
      assumptionsJson := Json.mkObj [("status", Json.str o.status), ("assumed", false), ("time_ms", toJson t),
        ("reason", Json.str (outcomeReason o))]
      lines := lines.push s!"  ⚠️ The abstract assumptions could not be checked ({o.status}: {outcomeReason o}), \
        so they are not assumed."
  -- 2. One query per concrete safety clause.
  let mut clauseJsons : Array Json := #[]
  let mut failing : Array Name := #[]       -- T fails (any classification)
  let mut reachable : Array Name := #[]     -- … and `C` reaches a violation
  let mut unreachable : Array Name := #[]   -- … and no violation within `classify_depth`
  let mut inconclusive : Array Name := #[]  -- T or its classification undecided
  let mut notCovered : Array Name := #[]
  let mut vacuous : Array Name := #[]       -- failing, and P_A does not constrain the projection
  for c in cClauses do
    let hyps? : Option (Array Name) := match spec.propertyMap with
      | none => some aClauses
      | some m => (m.find? (·.1 == c)).map (·.2)
    let some hyps := hyps?
      | notCovered := notCovered.push c
        clauseJsons := clauseJsons.push (Json.mkObj [("concrete", toJson c), ("status", "not_covered")])
        lines := lines.push s!"  · {c}: not covered by the `property` block (not checked)"
        continue
    let hypsStr := if hyps.isEmpty then "(no abstract safety clause)" else ", ".intercalate (hyps.toList.map toString)
    let (o, cex?, t, st) ← runObligation ctx (.transfer c hyps assumeA) fmf timeout showQueries stx
    totalTime := totalTime + t
    totalSolver := totalSolver + st
    let base : List (String × Json) := [("concrete", toJson c), ("abstract", toJson hyps),
      ("status", Json.str (match o with | .unsat => "valid" | .sat _ => "counterexample" | _ => "unknown")),
      ("time_ms", toJson t), ("solver_time_ms", toJson st)]
    match o with
    | .unsat =>
      clauseJsons := clauseJsons.push (Json.mkObj base)
      lines := lines.push s!"  ✅ {c} ⇐ {hypsStr}: valid ({t} ms)"
    | .sat _ =>
      failing := failing.push c
      let cex := cex?.getD (Json.mkObj [])
      let mut text := s!"  ❌ {c} ⇐ {hypsStr}: NOT implied ({t} ms). A state (any state, not \
        necessarily reachable) whose projection satisfies {hypsStr} but which violates {c}:\n\
        {indentLines (formatCex cex) "  "}"
      -- 3. Classify: does `C` itself reach a violation of `c`?
      let mut classification := Json.mkObj [("kind", "skipped")]
      if classifyDepth > 0 then
        let mut perDepth : Array Json := #[]
        let mut decided := false
        for d in [0:classifyDepth+1] do
          let (ro, rcex?, rt, rst) ← runObligation ctx (.reach d #[c]) fmf timeout showQueries stx
          totalTime := totalTime + rt
          totalSolver := totalSolver + rst
          perDepth := perDepth.push (Json.mkObj [("depth", toJson d), ("status", Json.str ro.status),
            ("time_ms", toJson rt), ("solver_time_ms", toJson rst)])
          match ro with
          | .unsat => pure ()
          | .sat _ =>
            let rcex := rcex?.getD (Json.mkObj [])
            classification := Json.mkObj [("kind", "reachable_violation"), ("depth", toJson d),
              ("trace", (rcex.getObjValD "concrete")), ("per_depth", Json.arr perDepth)]
            reachable := reachable.push c
            text := text ++ s!"\n    Classification: REACHABLE. {ctx.C.name} itself violates {c}: an execution \
              of {d} step(s) from an initial state (for some size of the sorts) reaches a violating state, so \
              no abstraction can help; fix the concrete model or the property:\n\
              {indentLines (Veil.TraceDisplay.formatTrace (rcex.getObjValD "concrete")) "  "}"
            decided := true
            break
          | _ =>
            classification := Json.mkObj [("kind", "unknown"), ("depth", toJson d),
              ("status", Json.str ro.status), ("reason", Json.str (outcomeReason ro)),
              ("per_depth", Json.arr perDepth)]
            inconclusive := inconclusive.push c
            text := text ++ s!"\n    Classification: inconclusive ({ro.status} at depth {d}; no reachable \
              violation up to depth {d - 1}). {outcomeReason ro}"
            decided := true
            break
        unless decided do
          unreachable := unreachable.push c
          -- Do the abstract clauses exclude any projected state at all? If not,
          -- the abstraction says nothing about `c` (e.g. a constant projection).
          let (vo, _, vt, vst) ← if hyps.isEmpty then pure (Outcome.unsat, none, 0, 0)
            else runObligation ctx (.constrains hyps assumeA) fmf timeout showQueries stx
          totalTime := totalTime + vt
          totalSolver := totalSolver + vst
          let constrains : Json := match vo with
            | .unsat => false | .sat _ => true | _ => Json.null
          if vo matches .unsat then vacuous := vacuous.push c
          classification := Json.mkObj [("kind", "not_reachable_within"), ("depth", toJson classifyDepth),
            ("per_depth", Json.arr perDepth), ("abstract_constrains_projection", constrains)]
          let pa := if hyps.isEmpty then "True" else " ∧ ".intercalate (hyps.toList.map toString)
          text := text ++ s!"\n    Classification: not reachable within {classifyDepth} steps. No execution of \
            at most {classifyDepth} steps from an initial state of {ctx.C.name} (for any size of the sorts) \
            violates {c}, so the counterexample above is most likely unreachable."
          if vo matches .unsat then
            text := text ++ s!"\n    ⚠️ But the abstraction is VACUOUS for {c}: {pa} holds for the projection of \
              EVERY concrete state, so it carries no information about {c}, and a concrete invariant would \
              have to establish {c} on its own. Check the state_map and the abstract safety clauses."
          else
            text := text ++ s!"\n    This does NOT reject the abstraction: proving {ctx.C.name} will need a \
              concrete-only invariant J with ({pa})(state_map s) ∧ J(s) → {c}(s)."
      else
        inconclusive := inconclusive.push c
        text := text ++ "\n    Classification: skipped (classify_depth := 0), so it is not known whether \
          the counterexample is reachable."
      clauseJsons := clauseJsons.push (Json.mkObj (base ++ [("counterexample", cex),
        ("classification", classification)]))
      lines := lines.push text
    | _ =>
      inconclusive := inconclusive.push c
      clauseJsons := clauseJsons.push (Json.mkObj (base ++ [("solver_status", Json.str o.status),
        ("reason", Json.str (outcomeReason o))]))
      lines := lines.push s!"  ⚠️ {c} ⇐ {hypsStr}: {o.status} ({t} ms), NOT established. {outcomeReason o}"
  -- A reachable violation is definitive; otherwise anything undecided makes the
  -- verdict unknown; failures only on unreachable states need an invariant J.
  let result := if !reachable.isEmpty then "does_not_transfer"
    else if !inconclusive.isEmpty then "unknown"
    else if !unreachable.isEmpty then "needs_concrete_invariant"
    else "transfers"
  let json := Json.mkObj [("kind", "refinement_transfer"), ("result", Json.str result),
    ("refinement", toJson spec.name), ("concrete", toJson spec.concrete), ("abstract", toJson spec.abstract),
    ("clauses", Json.arr clauseJsons), ("assumptions", assumptionsJson),
    ("not_covered", toJson notCovered), ("vacuous", toJson vacuous),
    ("classify_depth", toJson classifyDepth), ("time_ms", toJson totalTime),
    ("solver_time_ms", toJson totalSolver)]
  IO.println json.compress
  let body := "\n".intercalate lines.toList
  let header := match result with
    | "transfers" =>
      if cClauses.size == notCovered.size then s!"✅ No concrete safety clause to transfer"
      else s!"✅ The checked safety clauses of {spec.concrete} follow from those of {spec.abstract} through \
        the projection (for every theory and state)"
    | "does_not_transfer" => s!"❌ Property transfer fails for {spec.concrete} ⊑ {spec.abstract}: \
        {spec.concrete} itself reaches a violation of {reachable.toList}, so no abstraction can establish it"
    | "needs_concrete_invariant" =>
      if vacuous.isEmpty then s!"⚠️ The abstraction is not rejected, but {failing.toList} \
        do(es) not follow from the abstract safety clauses on all states, only (as far as checked) on \
        reachable ones: the concrete proof will need a concrete-only invariant J"
      else s!"⚠️ {failing.toList} do(es) not follow from the abstract safety clauses, and for {vacuous.toList} \
        the abstraction is VACUOUS: its safety clauses hold on every projected state, so they say nothing \
        about the concrete model"
    | _ => s!"⚠️ Property transfer inconclusive for {inconclusive.toList}; this is NOT a success"
  let msg := m!"{header}\n{body}"
  match expect? with
  | none =>
    if result == "transfers" then logInfoAt stx msg
    else if result == "needs_concrete_invariant" then logWarningAt stx msg
    else if result == "does_not_transfer" && !veil.violationIsError.get (← getOptions) then logInfoAt stx msg
    else logErrorAt stx msg
  | some e =>
    let ok := match e with
      | .transfers => result == "transfers"
      | .fails cs => result == "does_not_transfer" &&
          cs.all reachable.contains && reachable.all cs.contains
      | .needsInvariant cs => result == "needs_concrete_invariant" &&
          cs.all failing.contains && failing.all cs.contains
    if ok then logInfoAt stx m!"(expected) {msg}"
    else logErrorAt stx m!"unexpected result (see `expect`):\n{msg}"

/-! ## Safety BMC

`#safety_bmc (depth := k)`, inside a module after `#gen_spec`: bounded model
checking of the module's own `safety` clauses, for every size of its
uninterpreted sorts and every theory within its assumptions (with
`(clauses := all)`, of its `invariant` clauses too: a sketch's candidates). One query per
depth `d = 0, 1, …, k` (all the clauses together, `.reach d clauses`) asks for a
`d`-step execution from an initial state to a state violating one of them. The
sweep stops at the first answer that is not `unsat`, at `refinement.deadline`,
or after `k`: an `unknown` is never stepped over. It prints one JSON object
(`"kind": "safety_bmc"`): `result` (`no_violation_found` up to `depth_checked`,
`found_violation`, `unknown`, `budget_exhausted`, `not_applicable` when the
solver cannot take a query, e.g. a field type it does not translate), and
`per_depth`. A violation comes with its trace, in the view encoding
(`State (FieldAbstractType …)`, as `#replay_model … view` reads it), and the
solver's instance as Lean terms (`instance.sorts`, `instance.theory`), or why
there are none (`instance_error`). Nothing here is a verdict: the driver
replays the trace on that instance before it believes it. -/

/-- The context of a check of module `n` against itself: no maps, every sort its own. -/
def selfCtx (n : Name) : CommandElabM Ctx := do
  let mod ← getModuleOrCurrent n
  throwIfMissing (← getEnv) (n ++ assembledRTSName) "Run `#safety_bmc` after `#gen_spec`."
  let sorts := (mod.parameters.filter fun p => match p.kind with
    | .sort _ | .userParameter => true | _ => false).map fun p => (p.name, (mkIdent p.name).raw)
  mkCtx { name := n ++ `safety_bmc, concrete := n, «abstract» := n, sortMap := sorts,
          stateMapFn := .anonymous, theoryMapFn := .anonymous, actionMap := #[] } (allowCurrent := true)

/-- The trace of a `.reach` model, and its instance as Lean terms: the sorts as
`{ s := Fin n, … }`, the theory as the pretty-printed model value. -/
def extractSafetyCex (ctx : Ctx) (d : Nat) (model : Smt.Model) : TermElabM Json := do
  withoutModifyingEnv do
  activateScoped ctx.C.name
  resetSynthInstanceCache
  let vt ← buildTraceFromModel model ctx.C d
  let found ← unsafe vt.toJson
  let names := (← liftCommandElabM ctx.C.uninterpretedParamIdents).map (·.getId)
  let sizes := names.map fun n => (n, (vt.sortInstInfo.find? (·.1 == n)).map (·.2))
  let sortsTerm : Except String Json := do
    let fields ← sizes.mapM fun (n, size?) => match size? with
      | some s => if s.startsWith "Fin " then pure s!"{n} := {s}" else throw s!"sort {n} is {s}, not a `Fin`"
      | none => throw s!"the model gives no size for sort {n}"
    pure (Json.str ("{ " ++ ", ".intercalate fields.toList ++ " }"))
  let theoryText ← if ctx.C.immutableComponents.isEmpty then pure "{ }" else
    withOptions (fun o => o |>.setBool `pp.structureInstances true |>.setBool `pp.fieldNotation false
        |>.setBool `pp.fullNames true) do
      pure ((← Meta.ppExpr vt.theoryExpr).pretty 100000)
  let steps := Json.mkObj [("instantiation", found.getObjValD "instantiation"),
    ("theory", found.getObjValD "theory"), ("states", found.getObjValD "states")]
  return match sortsTerm with
    | .ok sorts => Json.mkObj [("trace", steps),
        ("instance", Json.mkObj [("sorts", sorts), ("theory", Json.str (theoryText.replace "\n" " "))])]
    | .error e => Json.mkObj [("trace", steps), ("instance_error", Json.str e)]

/-- Attribute a BMC witness to clauses whose final-state flags are false. -/
private def safetyViolations (clauses : Array Name) (model : Smt.Model) : TermElabM (Array Name) := do
  let mut failed : Std.HashSet Name := {}
  let names := clauses.mapIdx fun i clause => ((safetyFlag i).getId, clause)
  let lookup : Std.HashMap Name Name := Std.HashMap.ofList names.toList
  for (key, value) in model.values do
    if let some name ← getExprName model.ctx key then
      if let some clause := lookup[name]? then
        -- The SMT bridge can reconstruct Boolean assignments as propositions.
        if value.isConstOf ``False || value.isConstOf ``Bool.false then
          failed := failed.insert clause
  return clauses.filter failed.contains

@[command_elab safetyBmcCmd]
def elabSafetyBmc : CommandElab := fun stx => do
  let some current := (← localEnv.get).currentModule
    | throwError "#safety_bmc runs inside a Veil module, after `#gen_spec`"
  let mut depth := 10
  let mut timeout := veil.smt.timeout.get (← getOptions)
  let mut fmf := FmfMode.auto
  let mut all := false
  for (o, k, v) in optEntries ``symRefOpt stx[1] do
    match k with
    | "depth" => depth := v.isNatLit?.getD depth
    | "timeout" => timeout := v.isNatLit?.getD timeout
    | "fmf" => fmf ← parseFmf v
    | "clauses" =>
      if v.isIdent && v.getId == `all then all := true
      else if v.isIdent && v.getId == `safety then all := false
      else throwErrorAt v "clauses is all or safety"
    | _ => throwErrorAt o "unknown option {k}; expected depth, timeout, fmf or clauses"
  let ctx ← selfCtx current.name
  let clauses := if all then ctx.C.checkableInvariants.map (·.name) else safetyNames ctx.C
  let base := [("kind", Json.str "safety_bmc"), ("module", toJson ctx.C.name), ("depth_bound", toJson depth),
    ("clauses", toJson clauses)]
  if clauses.isEmpty then
    IO.println (Json.mkObj ([("result", Json.str "no_safety_clauses"), ("depth_checked", .null),
      ("reason", Json.str "the model declares no checkable safety clauses")] ++ base)).compress
    return
  let mut perDepth : Array Json := #[]
  let mut total := 0
  let mut final : Option (Nat × Outcome × Option Json) := none
  for d in [0:depth+1] do
    let ob := Obligation.reach d clauses
    let deadline := Native.refinement.deadline.get (← getOptions)
    let (outcome, cex?, time, solverTime) ← if deadline != 0 &&
        deadline - (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat < 1000 then
      pure (.unknown "check deadline exhausted", none, 0, 0)
    else do
      let (stmt, hyps) ← mkQuery ctx ob (reportClauses := true)
      let tac ← mkTactic ctx hyps fmf (ob.unfold ctx)
      runQuery stmt tac (ctx.spec.name ++ Name.mkSimple s!"depth_{d}") timeout fun model => do
        let failed ← safetyViolations clauses model
        let witness ← try extractSafetyCex ctx d model catch ex =>
          pure (Json.mkObj [("extraction_error", Json.str (← ex.toMessageData.toString))])
        return if failed.isEmpty then witness else witness.setObjVal! "violates" (toJson failed)
    total := total + time
    perDepth := perDepth.push (Json.mkObj ([("depth", toJson d), ("status", Json.str outcome.status),
      ("time_ms", toJson time), ("solver_time_ms", toJson solverTime)] ++
      (match outcome with | .unknown r | .error r => [("reason", Json.str r)] | _ => [])))
    match outcome with
    | .unsat => pure ()
    | _ => final := some (d, outcome, cex?); break
  let checked : Json := match final with
    | none => toJson depth
    | some (d, _, _) => if d == 0 then Json.null else toJson (d - 1)
  let common := ("depth_checked", checked) :: ("per_depth", Json.arr perDepth) :: ("time_ms", toJson total) :: base
  let json := match final with
    | none => Json.mkObj (("result", Json.str "no_violation_found") :: common)
    | some (d, .sat _, cex?) =>
      let cex := cex?.getD (Json.mkObj [("extraction_error", Json.str "the solver gave no model")])
      let known := if clauses.size == 1 then [("violates", toJson clauses)] else []
      Json.mkObj ([("result", Json.str "found_violation"), ("depth", toJson d)] ++
        (match cex with | .obj kvs => kvs.toList | _ => []) ++ known ++ common)
    | some (d, outcome, _) =>
      let reason := match outcome with | .unknown r | .error r => r | _ => ""
      let result := if reason == "check deadline exhausted" then "budget_exhausted"
        else if outcome.status == "error" then "not_applicable" else "unknown"
      Json.mkObj ([("result", Json.str result), ("depth", toJson d), ("reason", Json.str reason)] ++ common)
  IO.println json.compress

end Veil.ModelChecker.Refinement.Symbolic
