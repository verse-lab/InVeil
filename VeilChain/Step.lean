import VeilHarness.ModelNames
import VeilHarness.QuietGrind
import VeilChain.Compose
import VeilChain.EnumMap
import VeilChain.Sim
import VeilChain.Bridge
import VeilRefinement.Registry

/-!
# `#chain_step`: the obligations of one step, stated and proved

    #chain_step R : C => A
      preserve [p₁, …] from [q₁, …]   -- optional: property transport from A to C
      kind modify_action            -- optional: delete_field, modify_action, abstract_type
      sort_map t := Nat             -- optional: an abstract sort of `A`, as a type of `C`
      state_map s => { f := s.f, … }
      theory_map th => { … }        -- optional: `{}` when `A` has no immutables
      coupled_by [c₁, c₂]           -- optional: clauses of `C`, proved on their own
      action_map
        a x y => b x                -- `a`'s label to `b`'s, with witnesses for `b`'s parameters
        a' x => stutter

`C` and `A` are Veil modules, imported (each version is compiled on its own). The command reads
both from the environment: each module's sorts (the explicit `Type` parameters of its assembled
`relationalTransitionSystem`), `A`'s state fields, and `C`'s action labels. It declares, under `R`:
- `R.α` and `R.tm`: the state and theory maps, on the canonical instantiation of both modules
  (their assembled systems' types);
- `R.ext`: extensionality of `A`'s state, one hypothesis per field;
- `R.J`: the conjunction of the coupling clauses at the canonical instantiation;
- `R.sim_assumptions` (by `chain_assu`), `R.sim_init` and, for each action `a` of `C`, `R.sim_a`:
  the obligations, proved by `chain_sim` after unfolding the label to the action's transition;
- `R.simulation`: the `VeilChain.Simulation` they make, for `VeilChain.sim_covers`.

Each `chain_sim` prints its leaves as one JSON line. A residual leaf is admitted, so all residuals
are reported in one run; the step is not accepted while any remains (its theorems use `sorryAx`).
A sort of `A` is a sort of `C` of the same name, or given by `sort_map` (an abstracted type: its
instance's carrier, with the theory map giving the operations).
-/

namespace VeilChain.Step
open Lean Elab Command Term Meta

/-- `A p₁ … pₙ => B t₁ … tₘ`, or `=> stutter`. With `with x₁ … xₖ`, the terms may also name the values
`A` picks (`let x :| …`, its picks at its top level, in order): on each path of `A`'s step, the step's
picked values take those names, and the abstract action is chosen there. -/
syntax chainActionEntry := ident (ppSpace colGt ident)* (" with " (ppSpace colGt ident)+)? " => "
  (&"stutter" <|> (ident (ppSpace colGt term:max)*))

syntax chainSortEntry := ident " := " term

syntax chainPreserve := &" preserve " "[" ident,* "]" &" from " "[" ident,* "]"

syntax (name := chainStep) "#chain_step " ident " : " ident " => " ident
  (chainPreserve)?
  -- Not reserved: a model's field may be called `kind`.
  (&" kind " ident (&" align_conditions")?)?
  (" sort_map " sepBy1(chainSortEntry, ", "))?
  " state_map " ident " => " term
  (" theory_map " ident " => " term)?
  (" coupled_by " "[" ident,* "]")?
  " action_map " manyIndent(chainActionEntry) : command

/-- The driver supplies target instances for a step-0 link. With a list carrier the link is
elaborated at the models' proof instantiations and the same defaults are used in composition. -/
structure Step0Instances where
  atInstantiation : Bool := false
  entries : Array (Name × Term) := #[]
  deriving Inhabited

initialize step0Instances : SimplePersistentEnvExtension (Name × Step0Instances)
    (Std.HashMap Name Step0Instances) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, info) => m.insert n info
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (n, info) => m.insert n info) m) {} }

syntax (name := chainStep0Instances) "#chain_step0_instances " ident (&" at_instantiation")?
  " [" chainSortEntry,* "]" : command

@[command_elab chainStep0Instances] def elabChainStep0Instances : CommandElab := fun stx => do
  let entries := stx[4].getSepArgs.map fun e => (e[0].getId, (⟨e[2]⟩ : Term))
  let info : Step0Instances := { atInstantiation := !stx[2].isNone, entries }
  modifyEnv (step0Instances.addEntry · (stx[1].getId, info))

private def withStep0Instances (entries : Array (Name × Term)) (body : Term) : CommandElabM Term :=
  entries.foldrM (init := body) fun (_, value) body => `(letI := $value; $body)

/-- The explicit `Type` parameters of a module's assembled transition system: its sorts. -/
def moduleSorts (mod : Name) : MetaM (Array Name) := do
  let info ← getConstInfo (mod ++ `relationalTransitionSystem)
  forallTelescope info.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← inferType x).isType then out := out.push d.userName
    return out

/-- Rebuild the target's enum dictionaries on the source carrier. The projections of the new
dictionary reduce to the source constants, so the link uses the same enum values on both sides. -/
private def shareEnumInstances (step cMod aMod : Name) (cSorts aSorts : Array Name) :
    CommandElabM Step0Instances := do
  let env ← getEnv
  let enumClass (mod sort : Name) := mod ++ sort.appendAfter "_EnumClass"
  let cEnums := cSorts.filter fun s => env.contains (enumClass cMod s)
  let aEnums := aSorts.filter fun s => env.contains (enumClass aMod s)
  for sort in cEnums do
    if aSorts.contains sort && !aEnums.contains sort then
      throwError "the step changes enum `{sort}`; remove the sort entirely or keep its enum declaration"
  let mut entries := #[]
  for sort in aEnums do
    let c := enumClass cMod sort
    let a := enumClass aMod sort
    unless cEnums.contains sort do
      throwError "the step adds enum `{sort}`; a new enum needs an `abstract_type` step with an explicit map"
    let fields := getStructureFields env c
    unless fields == getStructureFields env a do
      throwError "the step changes enum `{sort}`; keep its declaration and constants in their original order"
    let values ← fields.mapM fun field =>
      `(Lean.Parser.Term.structInstField| $(mkIdent field):ident := $(mkIdent (c ++ field)):ident)
    let value ← `(term| ({ $values:structInstField,* } : $(mkIdent a) _))
    entries := entries.push (sort.appendAfter "_Enum", value)
  let info : Step0Instances := { entries }
  -- The composition uses these same dictionaries to instantiate the rest of the chain.
  unless entries.isEmpty do modifyEnv (step0Instances.addEntry · (step, info))
  return info

/-- The fields of a module's state structure. -/
def stateFields (mod : Name) : CommandElabM (Array Name) := do
  return getStructureFields (← getEnv) (mod ++ `State)

/-- The action labels of a module: each constructor's short name and its explicit parameters'
count. -/
def labels (mod : Name) : MetaM (Array (Name × Nat)) := do
  let some (.inductInfo ind) := (← getEnv).find? (mod ++ `Label) | throwError "no {mod}.Label"
  ind.ctors.toArray.mapM fun c => do
    let info ← getConstInfo c
    let n ← forallTelescope info.type fun xs _ => xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
    return (c.componentsRev.head!, n.size)

/-- The action definitions to unfold to see their picks before Veil's quantifier
simplifier rewrites `(p ∧ q) → post` as `p → q → post`. Follow calls to
registered procedures as their precomputed WPs have undergone the same rewrite. -/
private partial def pickDefinitions (m a : Name) : CommandElabM (Array Ident) := do
  let env ← getEnv
  let callees : Array Name := match Veil.ModelChecker.Refinement.findExportedModule? env m with
    | some mod => mod.procedures.flatMap fun (p : Veil.ProcedureSpecification) => #[m ++ p.name, m ++ Veil.toDoName p.name]
    | none => #[]
  let rec visit (n : Name) (seen : NameSet) : Array Ident := Id.run do
    if seen.contains n then return #[]
    let some body := (env.find? n).bind (·.value?) | return #[]
    let used := body.getUsedConstantsAsSet
    let nested := (callees.filter used.contains).flatMap fun c => visit c (seen.insert n)
    if nested.isEmpty && !used.contains ``Veil.VeilM.pickSuchThat then return #[]
    return #[mkIdent n] ++ nested
  return visit (m ++ Veil.toExtName a) {}

/-- Construct the transition directly from the action WP, keeping the antecedent
of every constrained pick intact. Both sides use the same guard and field normal form. -/
macro "chain_pick_transition" "[" defs:ident,* "]" loc:(Parser.Tactic.location)? : tactic => do
  let lemmas ← defs.getElems.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
  `(tactic| (dsimp only [Veil.VeilM.toTransitionDerived, Veil.VeilSpecM.toTransitionDerived,
                         Loom.Cont.inv, Loom.Order.compl, $lemmas,*] $[$loc]?
             simp only [wpSimp, substateSimp, fieldRepresentationSetSimpPost, and_true, true_and,
                        true_implies, Veil.not_if, Classical.not_not, Classical.not_imp, not_and,
                        not_or, not_exists, Classical.not_forall] $[$loc]?))

register_option chain.useDerivedTransitions : Bool := {
  defValue := false
  descr := "Use the action's derived transition equation for constrained picks"
}

private def transitionPair (c a : Name) (src dst : Name) (h : Ident) (init := false) :
    CommandElabM (TSyntax `tactic × TSyntax `tactic) := do
  let sourceDefs ← pickDefinitions c src
  let toDefs ← pickDefinitions a dst
  let eqn (m act : Name) := mkIdent (m ++ Veil.toExtName act ++ `derived_eq)
  if chain.useDerivedTransitions.get (← getOptions) || (sourceDefs.isEmpty && toDefs.isEmpty) then
    if init then return (← `(tactic| skip), ← `(tactic| skip))
    return (← `(tactic| rw [$(eqn c src):ident] at $h:ident),
            ← `(tactic| rw [$(eqn a dst):ident]))
  let sourceDefs := if sourceDefs.isEmpty then #[mkIdent (c ++ Veil.toExtName src)] else sourceDefs
  let toDefs := if toDefs.isEmpty then #[mkIdent (a ++ Veil.toExtName dst)] else toDefs
  let preC ← if init then `(tactic| rw [← $(eqn c src):ident] at $h:ident) else `(tactic| skip)
  let preA ← if init then `(tactic| rw [← $(eqn a dst):ident]) else `(tactic| skip)
  return (← `(tactic| ($preC:tactic; chain_pick_transition [$sourceDefs,*] at $h:ident)),
          ← `(tactic| ($preA:tactic; chain_pick_transition [$toDefs,*])))

/-- A registered module's `trusted invariant`s, in declaration order (none when it is not registered). -/
def trustedClauses (mod : Name) : CommandElabM (Array Name) := do
  match Veil.ModelChecker.Refinement.findExportedModule? (← getEnv) mod with
  | some m => return m.trustedInvariants.map (·.name)
  | none => return #[]

/-- A module's clause arguments at the canonical instantiation, its sorts given as terms (`sorts`:
each sort's name and the term it stands for). -/
def canonArgs (m : Name) (sorts : Array (Name × Term)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.namedArgument)) := do
  let q (n : Name) : Ident := mkIdent (m ++ n)
  let vs := sorts.map (·.2)
  let base ← sorts.mapM fun (n, v) => `(Lean.Parser.Term.namedArgument| ($(mkIdent n) := $v))
  return base ++ #[← `(Lean.Parser.Term.namedArgument| (ρ := $(q `Theory) $vs*)),
    ← `(Lean.Parser.Term.namedArgument| (σ := $(q `State) ($(q `FieldAbstractType) $vs*))),
    ← `(Lean.Parser.Term.namedArgument| (χ := $(q `FieldAbstractType) $vs*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep := $(q `instAbstractFieldRepresentation) $vs*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep_lawful := $(q `instLawfulAbstractFieldRepresentation) $vs*))]

/-- The clauses `cs` of module `m` at `th s`, conjoined and ended by `True`. -/
def clauseConj (m : Name) (args : Array (TSyntax ``Lean.Parser.Term.namedArgument)) (cs : Array Name)
    (th s : Term) : CommandElabM Term := do
  cs.foldrM (init := ← `(True)) fun c acc => do
    let app : Term := ⟨Syntax.node .none ``Lean.Parser.Term.app
      #[(mkIdent (m ++ c)).raw, mkNullNode (args.map (·.raw) ++ #[th.raw, s.raw])]⟩
    `($app ∧ $acc)

/-- The tactic of a step's trusted obligation, `T th s → T' (map th) (map s)` after `intro _ h`: the
versions read the same fields of the same clauses (`inveil.chain` refuses a step that changes them), so
the maps' copies make it hold by definition; else, unfolded. -/
def trustedTactic (h : Ident) (unfolds : Array Ident) : CommandElabM (TSyntax `tactic) := do
  let ls ← unfolds.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  `(tactic| first
      | exact $h:ident
      | (simp only [$ls,*] at $h:ident ⊢; exact $h:ident)
      | (simp only [$ls,*] at $h:ident ⊢; simp_all))

/-! ### `#chain_signature M`: what the maps need of a version, as one JSON line

`{"kind": "chain_signature", "module", "sorts", "state", "theory", "actions": [{"name", "params"}],
"safety", "clauses", "trusted"}` (a registered module's `safety` clauses, the clauses it checks, its
trusted clauses),
read by `inveil.chain.Signature`. -/

syntax (name := chainSignature) "#chain_signature " ident : command

@[command_elab chainSignature] def elabChainSignature : CommandElab := fun stx => do
  let m := stx[1].getId
  let env ← getEnv
  unless env.contains (m ++ `relationalTransitionSystem) do
    throwErrorAt stx[1] "#chain_signature: {m} is not a Veil module with its specification generated"
  let sorts ← liftTermElabM <| moduleSorts m
  let state ← stateFields m
  let theory := if isStructure env (m ++ `Theory) then getStructureFields env (m ++ `Theory) else #[]
  let some (.inductInfo ind) := env.find? (m ++ `Label) | throwError "#chain_signature: no {m}.Label"
  let acts ← liftTermElabM <| ind.ctors.toArray.mapM fun c => do
    let ps ← forallTelescope (← getConstInfo c).type fun xs _ => xs.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      return if d.binderInfo.isExplicit then some d.userName.eraseMacroScopes.toString else none
    return Json.mkObj [("name", toJson c.componentsRev.head!.toString), ("params", toJson ps)]
  let names (xs : Array Name) : Json := toJson (xs.map (·.toString))
  -- As Veil registered them (none when the module is not registered): its `safety` clauses, the clauses
  -- it checks (`invariant`, `safety`: what its VCs prove), and its `trusted invariant`s (assumed, never
  -- proved; its `Invariants` conjoins them with the checked ones).
  let (safety, clauses, trusted) := match Veil.ModelChecker.Refinement.findExportedModule? env m with
    | some mod => ((mod.assertions.filter (·.kind matches .safety)).map (·.name),
        (mod.assertions.filter (·.kind matches .invariant | .safety)).map (·.name),
        (mod.assertions.filter (·.kind matches .trustedInvariant)).map (·.name))
    | none => (#[], #[], #[])
  IO.println (Json.mkObj [("kind", "chain_signature"), ("module", toJson m.toString),
    ("sorts", names sorts), ("state", names state), ("theory", names theory),
    ("actions", toJson acts), ("safety", names safety), ("clauses", names clauses),
    ("trusted", names trusted)]).compress

/-- Replace identifiers by terms (an abstract sort of a version by its type in the other). -/
partial def substIdents (subst : Array (Name × Term)) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ n _ => match subst.find? (·.1 == n) with
    | some (_, t) => t.raw
    | none => stx
  | .node info k args => .node info k (args.map (substIdents subst))
  | _ => stx

/-- A module's instance parameters other than the sorts' `Inhabited` (its enums' classes, its
`instantiate`d classes), as binders, from its assembled system's type: each with its pretty-printed
type, by which the binders of two versions are merged. `subst` maps its abstract sorts. -/
def instBinders (mod : Name) (subst : Array (Name × Term)) : TermElabM (Array (String × Name × Term)) := do
  let info ← getConstInfo (mod ++ `relationalTransitionSystem)
  forallTelescope info.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do continue
      let ty ← inferType x
      if ty.isAppOf ``Inhabited then continue
      let stx : Term := ⟨substIdents subst (← PrettyPrinter.delab ty)⟩
      out := out.push (toString (← PrettyPrinter.ppTerm stx), d.userName, stx)
    return out

/-- The binders of `C`'s instance parameters and of `A`'s not already among them (by type); an `A`
binder whose name is taken is renamed. -/
def mergedInstBinders (cMod aMod : Name) (aSubst : Array (Name × Term)) (aGiven : Array Name := #[]) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let c ← liftTermElabM <| instBinders cMod #[]
  let a ← if cMod == aMod then pure #[] else liftTermElabM <| instBinders aMod aSubst
  let mut out := #[]
  let mut keys := #[]
  let mut names := #[]
  for (k, n, ty) in c ++ a.filter (fun (_, n, _) => !aGiven.contains n) do
    if keys.contains k then continue
    let n := if names.contains n then n.appendAfter "_new" else n
    keys := keys.push k
    names := names.push n
    out := out.push (← `(bracketedBinder| [$(mkIdent n) : $ty]))
  return out

/-- A registered module's `prove_on_instantiation`: each fixed parameter and the term put in its place
(none when it has none). -/
def instantiationOf (mod : Name) : CommandElabM (Array (Name × Term)) := do
  match Veil.ModelChecker.Refinement.findExportedModule? (← getEnv) mod with
  | some m => match m._proofInstantiation with
    | some pi => return pi.entries.map fun e => (e.name, e.replacement)
    | none => return #[]
  | none => return #[]

/-- How a module's system is stated where its verification conditions are: at its instantiation
(`prove_on_instantiation`), if it has one. Its VC theorems drop the fixed parameters' binders, so a
statement about them binds only the parameters that stay, and applies the module's general constants
(its system, `Invariants`, clauses) with each fixed sort replaced by its term. A fixed instance is left
to instance resolution: Veil's constant for it is a reducible `inferInstance`. With no instantiation,
the sorts, the module's instance binders, and the same arguments as before. -/
structure ModuleView where
  /-- The binders of the parameters that stay: their sorts (with `Inhabited`) and instances. -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- Each sort of the module, in order: itself, or its fixed term. -/
  sortTerms : Array Term
  /-- The names of the sorts that stay. -/
  keptSorts : Array Ident
  /-- `(s := t)` for every sort: a general constant's sort arguments. -/
  allArgs : Array (TSyntax ``Lean.Parser.Term.namedArgument)

def moduleView (mMod : Name) : CommandElabM ModuleView := do
  let sorts ← liftTermElabM <| moduleSorts mMod
  let fixed ← instantiationOf mMod
  let kept := (sorts.filter fun s => !fixed.any (·.1 == s)).map mkIdent
  let sortBinders ← kept.flatMapM fun s =>
    return #[← `(bracketedBinder| ($s:ident : Type)), ← `(bracketedBinder| [Inhabited $s])]
  let insts ← liftTermElabM <| instBinders mMod #[]
  let instBinders ← (insts.filter fun (_, n, _) => !fixed.any (·.1 == n)).mapM fun (_, n, ty) =>
    `(bracketedBinder| [$(mkIdent n) : $ty])
  let env ← getEnv
  let sortTerms ← sorts.mapM fun s => match fixed.find? (·.1 == s) with
    | some (_, t) => do
      -- A list element declared in the module is in scope at the command that records the
      -- instantiation. Qualify it when reusing the term from a step or composition file.
      if let `(term| $ctor:ident $elem:ident) := t then
        let element := mMod ++ elem.getId
        if ctor.getId == ``List && !sorts.contains elem.getId && env.contains element then
          return ← `((List $(mkIdent element)))
      `(($t))
    | none => `($(mkIdent s):ident)
  let allArgs ← (sorts.zip sortTerms).mapM fun (n, t) => `(Lean.Parser.Term.namedArgument| ($(mkIdent n) := $t))
  return { binders := sortBinders ++ instBinders, sortTerms, keptSorts := kept, allArgs }

/-! ### `#chain_certificate NAME : M`: a version's certificate as an invariant of its system

`M`'s clauses (its `Invariants`) as an invariant of its assembled transition system, from the
module's own VCs (registered by `#inveil_gen_theorems` or named by Veil's
`#gen_theorems`), each turned into its step by `VeilChain.tr_of_wp`. Nothing is proved
again: the theorem's axioms are the VCs' (the solver's trusted answers, when the VCs have any).
-/

/-- Turn a VC into a theorem about the named transition. The defining equation connects the
action to that transition without reducing its program in either the VC or the assembled proof. -/
def declareTrForm (vcDecl derivedEq trName : Name) : MetaM Unit := do
  let info ← getConstInfo vcDecl
  let (ty, val) ← forallTelescope info.type fun xs body => do
    let body := body.consumeMData
    let_expr Veil.VeilM.meetsSpecificationIfSuccessfulAssuming m ρ σ α act assu pre post := body
      | throwError "#chain_certificate: {vcDecl} is not a WP-form VC"
    let heq := mkAppN (← mkConstWithLevelParams derivedEq) act.getAppArgs
    let some (_, _, tr) := (← instantiateMVars (← inferType heq)).eq?
      | throwError "#chain_certificate: {derivedEq} is not an equation"
    let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) α)
    let h := mkAppN (← mkConstWithLevelParams vcDecl) xs
    let proof := mkAppN (mkConst ``VeilChain.tr_of_wp) #[m, ρ, σ, α, inst, act, tr, heq, assu, pre, post, h]
    let stmt := mkAppN (mkConst ``Veil.Transition.meetsSpecificationIfSuccessfulAssuming) #[ρ, σ, tr, assu, pre, post]
    return (← mkForallFVars xs stmt, ← mkLambdaFVars xs proof)
  addDecl (Declaration.thmDecl (mkTheoremValEx trName [] ty val []))

register_option chain.partHeartbeats : Nat := {
  defValue := 200000
  descr := "Heartbeat budget (thousands) for the initializer or one action of a chain certificate."
}

private def certificatePart (name : Name) (build : MetaM Expr) : MetaM Expr := do
  let budget := chain.partHeartbeats.get (← getOptions) * 1000
  try
    withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) <| withCurrHeartbeats build
  catch e => throwError "#chain_certificate: {name}: {e.toMessageData}"

/-- Specialize the module parameters, leaving exactly the declared number of predicate
or action binders. Check each argument against the preceding dependent substitutions. -/
private def certificateApply (name : Name) (args : NameMap Expr) (remaining : Nat := 0) :
    MetaM Expr := do
  let fn ← mkConstWithLevelParams name
  forallTelescope (← inferType fn) fun xs _ => do
    unless remaining ≤ xs.size do throwError "{name}: expected {remaining} trailing binders"
    let mut actual := #[]
    for i in [:xs.size - remaining] do
      let x := xs[i]!
      let n ← x.fvarId!.getUserName
      let ty := (← inferType x).replaceFVars (xs.extract 0 i) actual
      if let some arg := args.find? n then
        if ← isDefEq (← inferType arg) ty then
          actual := actual.push arg
          continue
      let mut found := none
      for (_, arg) in args.toList do
        if ← isDefEq (← inferType arg) ty then
          if let some prev := found then
            unless ← isDefEq prev arg do
              throwError "{name}: ambiguous arguments for {n} : {ty}"
          found := some arg
      let some arg := found | throwError "{name}: no checked argument for {n} : {ty}"
      actual := actual.push arg
    return mkAppN fn actual

/-- Read the names and arguments of the application's checked parameter prefix. -/
private def certificateArgs (e : Expr) : MetaM (NameMap Expr) := do
  forallTelescope (← inferType e.getAppFn) fun xs _ =>
    (xs.zip e.getAppArgs).foldlM (init := {}) fun args (x, arg) => do
      return args.insert (← x.fvarId!.getUserName) arg

private def certificateSystemFields (sys : Expr) : MetaM (Expr × Expr × Expr × Expr × Expr × Expr) := do
  let some value ← unfoldDefinition? sys | throwError "#chain_certificate: cannot read {sys}"
  let_expr Veil.RelationalTransitionSystem.mk ρ σ label _ assu init next := value
    | throwError "#chain_certificate: expected the fields of {sys}"
  return (ρ, σ, label, assu, init, next)

/-- The fixed instances exported by `prove_on_instantiation` are checked definitions.
Its fixed sorts can also be read directly, from the types of their exported `Inhabited` witnesses. -/
private def withCertificateSystem (mod : Veil.Module) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let sys ← mkConstWithLevelParams (mod.name ++ `relationalTransitionSystem)
  let fixed := (mod._proofInstantiation.map (·.entries)).getD #[]
  let isFixed (n : Name) := fixed.any (·.name == n)
  let fixedInstance (n : Name) (args : NameMap Expr) :=
    certificateApply (mod.name ++ `proof_inst ++ n) args
  forallTelescope (← inferType sys) fun xs _ => do
    let (_, _, _, _, _, next) ← certificateSystemFields (mkAppN sys xs)
    let systemArgs ← certificateArgs next
    let names ← xs.mapM fun x => x.fvarId!.getUserName
    let mut kept := #[]
    let mut args : NameMap Expr := {}
    -- The system uses anonymous Inhabited binders, Veil's other declarations use a name per sort.
    let mut paramNames := #[]
    let mut sortNames := #[]
    for (x, n) in xs.zip names do
      let ty ← inferType x
      let n := if ty.isAppOfArity ``Inhabited 1 && !mod.parameters.any (·.name == n) then
          match xs.idxOf? ty.appArg!.consumeMData with
          | some i => names[i]!.appendAfter "_inhabited"
          | none => n
        else n
      paramNames := paramNames.push n
      if ty.isType then sortNames := sortNames.push n
      unless isFixed n do
        kept := kept.push x
        args := args.insert n x
        if ty.isType then
          let decName := n.appendAfter "_dec_eq"
          if let some dec := systemArgs.find? decName then args := args.insert decName dec
    for e in fixed do
      let n := e.name
      if sortNames.contains n then
        let inst ← fixedInstance (n.appendAfter "_inhabited") args
        let_expr Inhabited carrier := ← inferType inst
          | throwError "#chain_certificate: expected the carrier of {inst}"
        args := args.insert n carrier
      else if (← getEnv).contains (mod.name ++ `proof_inst ++ n) then
        args := args.insert n (← fixedInstance n args)
    let actual ← paramNames.mapM fun n => do
      let some arg := args.find? n | throwError "#chain_certificate: no checked value for {mod.name}.{n}"
      return arg
    k kept (mkAppN sys actual)

/-- The system's checked fields and the corresponding parameters for the VC declarations.
Keep the system Veil exports. Use the module's fixed dictionaries for its predicates and VCs. -/
private structure CertificateView where
  theory : Expr
  state : Expr
  label : Expr
  assu : Expr
  init : Expr
  next : Expr
  args : NameMap Expr
  inv : Expr
  trusted : Array Name
  sys : Expr

private def certificateView (mod : Veil.Module) (sys : Expr) : MetaM CertificateView := do
  let (ρ, σ, label, assu, init, next) ← certificateSystemFields sys
  -- The initializer and assumptions can use dictionaries absent from every action.
  let mut args ← certificateArgs next
  for field in #[init, assu] do
    for (n, arg) in (← certificateArgs field).toList do
      unless args.contains n do args := args.insert n arg
  let fixed := (mod._proofInstantiation.map (·.entries)).getD #[]
  for e in fixed do
    let name := mod.name ++ `proof_inst ++ e.name
    if (← getEnv).contains name then
      args := args.insert e.name (← certificateApply name args)
  let inv ← certificateApply (mod.name ++ `Invariants) args 2
  let trusted := mod.trustedInvariants.map (·.name)
  let sys ← if trusted.isEmpty then pure sys else
    withLocalDeclD `th ρ fun th => withLocalDeclD `s σ fun s => do
      let mut body := Lean.mkConst ``True
      for c in trusted.reverse do
        body := mkApp2 (mkConst ``And) (mkApp2 (← certificateApply (mod.name ++ c) args 2) th s) body
      return mkAppN (mkConst ``VeilChain.restrict) #[ρ, σ, label, sys, ← mkLambdaFVars #[th, s] body]
  return { theory := ρ, state := σ, label, assu, init, next, args, inv, trusted, sys }

private def registeredCertificateModule (m : Name) : CoreM Veil.Module := do
  let some mod := Veil.ModelChecker.Refinement.findExportedModule? (← getEnv) m
    | throwError "#chain_certificate: {m} is not registered (#register_module)"
  return mod

private def certificateType (v : CertificateView) : Expr :=
  mkAppN (mkConst ``Veil.RelationalTransitionSystem.Invariant) #[v.theory, v.state, v.label, v.sys, v.inv]

/-- The dry run uses exactly the same checked certificate type, before the VCs are proved. -/
elab "chain_certificate_type " m:ident : term => do
  let mod ← registeredCertificateModule m.getId
  withCertificateSystem mod fun vars sys => do
    mkForallFVars vars (certificateType (← certificateView mod sys))

/-- Prove equality of two applications of the same checked definition. Comparing their arguments
keeps the definition folded. An instantiated VC can use a different decision procedure than the
assembled system; the subsingleton equality lets us transport across it explicitly. -/
private def certificateCongr (a b : Expr) : MetaM Expr := do
  if a == b then return ← mkEqRefl a
  let (fn, aArgs, bArgs) := (a.getAppFn, a.getAppArgs, b.getAppArgs)
  unless fn == b.getAppFn && aArgs.size == bArgs.size do
    unless ← isDefEq a b do throwError "cannot connect {a} to {b}"
    return ← mkEqRefl a
  forallTelescope (← inferType fn) fun xs _ => do
    let mut actual := aArgs
    let mut proof ← mkEqRefl a
    for i in [:aArgs.size] do
      let (x, y) := (aArgs[i]!, bArgs[i]!)
      if x == y then continue
      let some binder := xs[i]? | throwError "argument {i + 1} differs in {fn}: {x} and {y}"
      let binderType ← inferType binder
      if binderType.isAppOf ``DecidableEq || binderType.isAppOf ``Decidable then
        unless ← withReducible (isDefEq x y) do
          let eq ← mkAppM ``Subsingleton.elim #[x, y]
          let ty := binderType.replaceFVars xs[:i].toArray actual[:i].toArray
          let funArg ← withLocalDeclD `dec ty fun d =>
            mkLambdaFVars #[d] (mkAppN fn (actual.set! i d))
          proof ← mkEqTrans proof (← mkAppM ``congrArg #[funArg, eq])
          actual := actual.set! i y
      else unless ← isDefEq x y do
        throwError "instance or argument {← binder.fvarId!.getUserName} differs in {fn}: {x} and {y}"
    return proof

private def certificateCast (a b h : Expr) : MetaM Expr := do
  if a == b then return h
  mkAppM ``Eq.mp #[← certificateCongr a b, h]

/-- The expected postcondition is the module's own conjunction. The arguments of
each `And.intro` are supplied directly, one per clause. -/
private def certificateConj (target : Expr) (proofs : Array Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? target
    | throwError "cannot read the conjuncts of {target}"
  let mut tail := body
  let mut parts := #[]
  for h in proofs[:proofs.size - 1] do
    let_expr And left right := tail | throwError "expected a conjunction at {tail}"
    parts := parts.push (left, right, h)
    tail := right
  return parts.foldr (init := proofs.back!) fun (left, right, h) rest =>
    mkApp4 (mkConst ``And.intro) left right h rest

private def certificateProofs (mod : Veil.Module) (v : CertificateView)
    (transitions : InVeil.VCDeclarations) (actName : Name) (params : Array Expr)
    (th s s' ha pre tr htr : Expr) (hTrusted : Option Expr) : MetaM Expr := do
  let clauses := mod.invariants.map (·.name)
  let mut proofs : NameMap Expr := {}
  if let some h := hTrusted then
    let mut rest := h
    for c in v.trusted do
      proofs := proofs.insert c (← mkAppM ``And.left #[rest])
      rest ← mkAppM ``And.right #[rest]
  let checked := clauses.filter (!v.trusted.contains ·)
  if let some first := checked[0]? then
    let applyVC (c : Name) := do
      return mkAppN (← certificateApply transitions[(actName, c)]! v.args params.size) params
    let firstVC ← applyVC first
    let_expr Veil.Transition.meetsSpecificationIfSuccessfulAssuming _ _ targetTr assu _ _ := ← inferType firstVC
      | throwError "expected a named transition VC, got {firstVC}"
    let ha ← certificateCast (mkApp v.assu th) (mkApp assu th) ha
    let hpre ← mkAppM ``And.intro #[ha, pre]
    let hstep ← certificateCast (mkApp3 tr th s s') (mkApp3 targetTr th s s') htr
    for c in checked do
      let vc ← if c == first then pure firstVC else applyVC c
      proofs := proofs.insert c (mkAppN vc #[th, s, s', hpre, hstep])
  let orderedProofs ← clauses.mapM fun c => do
    let some proof := proofs.find? c | throwError "missing proof of {c}"
    return proof
  certificateConj (mkApp2 v.inv th s') orderedProofs

syntax (name := chainCertificate) "#chain_certificate " ident " : " ident : command

private def certificateInit (mod : Veil.Module) (v : CertificateView)
    (transitions : InVeil.VCDeclarations) (goal : Expr) : MetaM Expr :=
  forallTelescope goal fun xs _ => do
    let #[th, s, ha, h] := xs | throwError "unexpected initializer premise {goal}"
    let init := mkApp2 v.init th s
    let some body ← unfoldDefinition? init | throwError "cannot read {init}"
    let body := body.consumeMData.headBeta
    let args := body.getAppArgs
    unless body.isAppOf (mod.name ++ `initializer ++ `ext ++ `tr) && args.size >= 3 do
      throwError "expected the named initializer transition, got {body}"
    let old := args[args.size - 2]!
    let tr := mkAppN body.getAppFn args[:args.size - 3].toArray
    let (htr, hTrusted) ← if v.trusted.isEmpty then pure (h, none) else
      pure (← mkAppM ``And.left #[h], some (← mkAppM ``And.right #[h]))
    let proof ← certificateProofs mod v transitions `initializer #[] th old s ha
      (mkConst ``True.intro) tr htr hTrusted
    mkLambdaFVars xs proof

private def certificateStep (mod : Veil.Module) (v : CertificateView)
    (transitions : InVeil.VCDeclarations) (goal : Expr) : MetaM Expr :=
  forallTelescope goal fun xs _ => do
    let #[th, s, lbl, s', ha, hInv, h] := xs | throwError "unexpected step premise {goal}"
    let .inductInfo labels ← getConstInfo (mod.name ++ `Label)
      | throwError "expected {mod.name}.Label"
    let trAt (l : Expr) :=
      mkAppN (mkConst ``Veil.RelationalTransitionSystem.tr)
        #[v.theory, v.state, v.label, v.sys, th, s, l, s']
    let motive ← withLocalDeclD `l v.label fun l => do
      mkLambdaFVars #[l] (← mkArrow (trAt l) (mkApp2 v.inv th s'))
    let labelParams := v.label.consumeMData.getAppArgs
    let cases := mkAppN (mkConst (mod.name ++ `Label ++ `casesOn) [0])
      (labelParams ++ #[motive, lbl])
    let sourceArgs ← certificateArgs v.next
    let (minors, _, _) ← forallMetaTelescope (← inferType cases)
    let branches ← labels.ctors.toArray.zipIdx.mapM fun (ctor, i) => do
      let .ctorInfo info ← getConstInfo ctor | throwError "expected a label constructor {ctor}"
      let actName := ctor.componentsRev.head!
      let some minor := minors[i]? | throwError "missing case for {ctor}"
      certificatePart actName <|
        forallBoundedTelescope (← inferType minor) info.numFields fun ps _ => do
          let label := mkAppN (mkConst ctor) (labelParams ++ ps)
          withLocalDeclD `hstep (trAt label) fun step => do
            let (raw, hTrusted) ← if v.trusted.isEmpty then pure (step, none) else
              pure (← mkAppM ``And.left #[step], some (← mkAppM ``And.right #[← mkAppM ``And.right #[step]]))
            let eq := mkAppN (← certificateApply (mod.name ++ actName ++ `ext ++ `derived_eq) sourceArgs ps.size) ps
            let some (_, lhs, tr) := (← inferType eq).eq?
              | throwError "expected a transition equation at {eq}"
            let htr := mkAppN (mkConst ``VeilChain.tr_at_of_eq)
              #[v.theory, v.state, lhs, tr, th, s, s', eq, raw]
            let proof ← certificateProofs mod v transitions actName ps th s s' ha hInv tr htr hTrusted
            mkLambdaFVars (ps.push step) proof
    mkLambdaFVars xs (mkApp (mkAppN cases branches) h)

@[command_elab chainCertificate] def elabChainCertificate : CommandElab := fun stx => do
  let (r, _) ← liftTermElabM <| mkDeclName (← getCurrNamespace) {} stx[1].getId
  let mod ← liftCoreM <| registeredCertificateModule stx[3].getId
  let clauses := mod.checkableInvariants.map (·.name)
  if mod.invariants.isEmpty then throwErrorAt stx[3] "#chain_certificate: {mod.name} has no clause"
  let labs ← liftTermElabM <| labels mod.name
  let registered := (InVeil.vcDeclarations.getState (← getEnv))[mod.name]?
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    let mut transitions : InVeil.VCDeclarations := {}
    for a in #[`initializer] ++ labs.map (·.1) do
      for c in clauses do
        let source ← match registered with
          | none => pure (mod.name ++ Name.mkSimple s!"{a}_{c}")
          | some vcs =>
            let some name := vcs[(a, c)]?
              | throwError "#chain_certificate: {mod.name} has no registered VC for {a} / {c}"
            pure name
        let deq := mod.name ++ a ++ `ext ++ `derived_eq
        let tr ← InVeil.freshVCDeclarationName (r ++ `inveil_vc_tr) a c
        declareTrForm source deq tr
        transitions := transitions.insert (a, c) tr
    withCertificateSystem mod fun vars sys => do
      let v ← certificateView mod sys
      let induction := mkAppN (mkConst ``Veil.RelationalTransitionSystem.invariant_of_inductive)
        #[v.theory, v.state, v.label, v.sys, v.inv]
      let (init, step) ← forallTelescope (← inferType induction) fun xs _ => do
        let #[init, step] := xs | throwError "#chain_certificate: unexpected induction premises"
        return (← inferType init, ← inferType step)
      let hinit ← certificatePart `initializer (certificateInit mod v transitions init)
      let hstep ← certificateStep mod v transitions step
      let ty ← mkForallFVars vars (certificateType v)
      let val ← mkLambdaFVars vars (mkApp2 induction hinit hstep)
      addDecl (Declaration.thmDecl (mkTheoremValEx r [] ty val []))

/-! ### `#chain_no_throw NAME : M`: no action of `M` throws

Per action `a`, Veil's own doesNotThrow VC, `(M.a.ext ps).doesNotThrowAssuming_ex Assumptions
Invariants ex`, with `ρ` and `σ` fixed as the final theorem fixes them, proved by Veil's
`veil_solve_wp_doesnotthrow` with reconstructed solver proofs, named `NAME.<a>`, reported as one
leaf `NAME/<a>/doesNotThrow` (a residual when it fails). With the final theorem (`M`'s clauses are
an invariant), no action throws from a reachable state.
-/

syntax (name := chainNoThrow) "#chain_no_throw " ident " : " ident : command

/-- Read the action VC from its exported `ext` and the system's own predicates.
Keep the no-throw telescope in its existing order: each sort and its inhabitant,
then the remaining instances, action arguments and exception identifier. -/
elab "chain_no_throw_type " m:ident a:ident arity:num : term => do
  let name := m.getId
  let sys ← mkConstWithLevelParams (name ++ `relationalTransitionSystem)
  forallTelescope (← inferType sys) fun xs _ => do
    let (_, _, _, assu, _, next) ← certificateSystemFields (mkAppN sys xs)
    let args ← certificateArgs next
    let equationName := name ++ a.getId ++ `ext ++ `derived_eq
    let equation ← certificateApply equationName args arity.getNat
    let inv ← certificateApply (name ++ `Invariants) args 2
    let sorts ← xs.filterM fun x => return (← inferType x).isType
    let mut sortParams := #[]
    for sort in sorts do
      sortParams := sortParams.push sort
      let n ← sort.fvarId!.getUserName
      if let some inhabited := args.find? (n.appendAfter "_inhabited") then
        if xs.contains inhabited then sortParams := sortParams.push inhabited
    let params := sortParams ++ xs.filter (!sortParams.contains ·)
    -- The left side uses the action's actual dictionaries, including the local
    -- decision procedures generated for its guards.
    forallTelescope (← inferType equation) fun ps ty => do
      let some (_, lhs, _) := ty.eq?
        | throwError "#chain_no_throw: could not specialize {equationName}"
      let_expr Veil.VeilM.toTransitionDerived mode ρ σ ret act := lhs
        | throwError "#chain_no_throw: expected the action in {equationName}"
      unless ps.size == arity.getNat do
        throwError "#chain_no_throw: unexpected action parameters in {equationName}"
      let lctx := ps.zipIdx.foldl (init := ← getLCtx) fun ctx (p, i) =>
        ctx.setUserName p.fvarId! (Name.mkSimple s!"p{i}")
      withLCtx lctx (← getLocalInstances) <| withLocalDeclD `ex₀ (mkConst ``Int) fun ex => do
        let goal := mkAppN (mkConst ``Veil.VeilM.doesNotThrowAssuming_ex)
          #[mode, ρ, σ, ret, act, assu, inv, ex]
        mkForallFVars ((params ++ ps).push ex) goal

def elabChainNoThrowTheorems (r mMod : Name) (hbLit : TSyntax `num) : CommandElabM Unit := do
  for (a, arity) in ← liftTermElabM <| labels mMod do
    let goal ← `(chain_no_throw_type $(mkIdent mMod) $(mkIdent a) $(Syntax.mkNumLit (toString arity)))
    let leaf := Syntax.mkStrLit s!"{r}/{a}/doesNotThrow"
    -- In `M`'s namespace (Veil's tactics name its definitions relative to it); the theorem at `NAME.<a>`.
    withScope (fun sc => { sc with currNamespace := mMod }) <|
    -- `open Veil M`, as in the module: its scoped instances (the field representations an action with
    -- `assert` needs) and the names Veil's tactics use unqualified.
    elabCommand (← `(open Classical Veil $(mkIdent mMod):ident in theorem $(mkIdent (`_root_ ++ r ++ a)) :
        $goal := by
      unhygienic intros
      chain_guard $(Syntax.mkStrLit s!"{r}/{a}") $hbLit (
        (set_option veil.smt.trust false in
          -- Veil's tactic tries the local-wp bridge only; on an `assert` it does not apply to (an
          -- arithmetic comparison), the conservative route, as `veil_solve_wp` falls back to.
          first | veil_solve_wp_doesnotthrow | (veil_intros; __veil_solve_wp_conservative))
        chain_report_closed $leaf "veil")))

def elabChainNoThrowCore (stx : Syntax) (hbLit : TSyntax `num) : CommandElabM Unit := do
  let r := stx[1].getId
  let mMod := stx[3].getId
  -- Veil's VC tactics read the current module: `M` (registered) while the theorems elaborate (their
  -- proofs start with this environment), the previous one back after.
  let some mod := Veil.ModelChecker.Refinement.findExportedModule? (← getEnv) mMod
    | throwErrorAt stx[3] "#chain_no_throw: {mMod} is not registered (#register_module)"
  let before := (Veil.localEnv.getState (← getEnv)).currentModule
  Veil.localEnv.modifyModule fun _ => mod
  try elabChainNoThrowTheorems r mMod hbLit
  finally Veil.localEnv.modify fun s => { s with currentModule := before }

/-- A step's checked clauses at its own canonical instantiation. The list is fixed when the step
is checked, so head clauses added during inference do not change the transport theorem. -/
private def declareProperty (name mod : Name)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (theory state : Term)
    (args : Array (TSyntax ``Lean.Parser.Term.namedArgument)) (clauses : Syntax)
    (instances : Array (Name × Term) := #[]) : CommandElabM Unit := do
  let (th, s) := (mkIdent `θ₀, mkIdent `σ₀)
  let body ← withStep0Instances instances (← clauseConj mod args (clauses.getSepArgs.map (·.getId)) th s)
  elabCommand (← `(open Classical in abbrev $(mkIdent name) $binders* : $theory → $state → Prop :=
    fun $th $s => $body))

private def declarePropertyTransport (step : Name) (hb : TSyntax `num)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (statement : Term) (unfolds : Array Ident := #[]) (instanceProof : Option (TSyntax `tactic) := none) :
    CommandElabM Unit := do
  let label := Syntax.mkStrLit s!"{step}/property"
  let tac ← match instanceProof with
    | some tac => pure tac
    | none => `(tactic| chain_property $label unfold [$unfolds,*])
  elabCommand (← `(open Classical in theorem $(mkIdent (step ++ `propertyTransport)) $binders* : $statement := by
    chain_guard $label $hb ($tac:tactic)))

/-- Transport a proof by equality of propositions after substituting the supplied maps.
Keeping an equality as the goal prevents an impossible guard from proving a different action. -/
private def instanceExact (proof : Term) (defs : Array Ident) : CommandElabM (TSyntax `tactic) := do
  let ls ← defs.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
  `(tactic| (
    refine Eq.mp ?_ $proof
    simp only [$ls,*, ghostRelSimp, getFrom, setIn, readFrom, id_eq,
      Veil.FieldRepresentation.get, decide_eq_true_eq] <;> exact Eq.refl _))

/-- Rebuild the conjunction of old properties from their corresponding instantiated clauses.
Each comparison uses just the mapped clause, independently of the model's assumptions. -/
private def instanceProperties (step cMod aMod : Name) (source target : Array Name)
    (trusted : Bool) : CommandElabM (TSyntax `tactic) := do
  let hyp := mkIdent `hproperties
  let mut rest : Term ← `($hyp:ident)
  let mut parts : NameMap Term := {}
  for c in target do
    parts := parts.insert c (← `(And.left $rest))
    rest ← `(And.right $rest)
  let mut proof ← `(tactic| exact True.intro)
  for c in source.reverse do
    let some part := parts.find? c | throwError "missing target property {c}"
    let check ← instanceExact part #[mkIdent (step ++ `α), mkIdent (step ++ `tm),
      mkIdent (cMod ++ c), mkIdent (aMod ++ c)]
    proof ← `(tactic| (
      constructor
      · $check:tactic
      · $proof:tactic))
  let extra ← if trusted then `(tactic| intro _) else `(tactic| skip)
  let key := Syntax.mkStrLit s!"{step}/property/instantiation"
  `(tactic| chain_report_closed $key "instantiation" by
    intro th st _
    $extra:tactic
    rintro ⟨$hyp:ident, _⟩
    cases th
    cases st
    $proof:tactic)

/-- `e` with the definitions `ds` at its head unfolded (and β-reduced), repeatedly. -/
private partial def unfoldListed (ds : Array Name) (e : Expr) : MetaM Expr := do
  let e ← whnfR (← instantiateMVars e)
  if let some c := e.getAppFn.constName? then
    if ds.contains c then
      if let some e' ← unfoldDefinition? e then return ← unfoldListed ds e'.headBeta
  return e

/-- A proof of the conjunction `goal` from `atoms` (proofs of the clauses), the definitions `ds`
unfolded on the way. -/
private partial def conjFromAtoms (ds : Array Name) (atoms : Array Expr) (goal : Expr) : MetaM Expr := do
  let goal ← unfoldListed ds goal
  if goal.isAppOfArity ``And 2 then
    return mkApp4 (mkConst ``And.intro) (goal.getArg! 0) (goal.getArg! 1)
      (← conjFromAtoms ds atoms (goal.getArg! 0)) (← conjFromAtoms ds atoms (goal.getArg! 1))
  if goal.isConstOf ``True then return mkConst ``True.intro
  for a in atoms do
    if ← isDefEq (← inferType a) goal then return a
  throwError "chain_conj_assemble: no hypothesis gives {goal}"

/-- A proof of the conjunction `goal` from `h`, a proof of a conjunction of the same clauses grouped
otherwise or repeated, the definitions `ds` unfolded in both. -/
def conjProofFrom (ds : Array Name) (h : Expr) (goal : Expr) : MetaM Expr := do
  let mut atoms := #[]
  let mut pending := #[(h, ← instantiateMVars (← inferType h))]
  while let some (pf, ty) := pending.back? do
    pending := pending.pop
    let ty ← unfoldListed ds ty
    if ty.isAppOfArity ``And 2 then
      let pf ← mkExpectedTypeHint pf ty
      pending := pending.push (mkProj ``And 1 pf, ty.getArg! 1) |>.push (mkProj ``And 0 pf, ty.getArg! 0)
    else atoms := atoms.push (← mkExpectedTypeHint pf ty)
  conjFromAtoms ds atoms goal

/-- `chain_conj_assemble h unfold [d…]`: the goal, a conjunction of clauses, from `h`, a conjunction
of the same clauses grouped otherwise or repeated, the definitions `d…` (batches' conjunctions)
unfolded in both. -/
syntax (name := chainConjAssemble) "chain_conj_assemble " ident " unfold " "[" ident,* "]" : tactic

@[tactic chainConjAssemble] def evalChainConjAssemble : Tactic.Tactic := fun stx => Tactic.withMainContext do
  let ds ← stx[4].getSepArgs.mapM fun d => realizeGlobalConstNoOverloadWithInfo d
  let some d := (← getLCtx).findFromUserName? stx[1].getId
    | throwError "chain_conj_assemble: no hypothesis {stx[1].getId}"
  let g ← Tactic.getMainGoal
  g.assign (← conjProofFrom ds d.toExpr (← g.getType))
  Tactic.replaceMainGoal []

/-- The conjunction an earlier batch proves invariant: `A.Jall` (a batch on top of others), else
`A.J`. -/
def batchConjunction (env : Environment) (a : Name) : Name :=
  if env.contains (a ++ `Jall) then a ++ `Jall else a ++ `J

/-! ### `#chain_compose`: the chain's final theorem

```
#chain_compose NAME : V0 := [S1, S2 with Coupling, …] certificate CERT property [p₁, …]
```
states that `V0`'s clauses `p₁ …` are an invariant of `V0`, and proves it from the steps (each a
`#chain_step`, with the coupling set its `coupled_by` was proved by, or a `#chain_ghost`) and the
certificate on the last version (an invariant of it). Each pullback uses its step's proved
property transport when the links were checked with `preserve`. Links without `preserve` and explicit
property terms use the whole-chain property obligation.

A step coupled by clauses of several batches is linked as `S with [C₁, …]`: the batches' invariants
together give the step's `J` (`chain_conj_assemble`). `S with C` keeps its meaning: `C`'s invariant
is the step's `J` as it is.
-/

syntax chainLink := ident (&" with " (ident <|> ("[" ident,* "]")))?

/-- A link's coupling batches, and whether they are given as a list (`S with [C₁, …]`). -/
def linkCouplings (link : Syntax) : Array Name × Bool :=
  if link[1].isNone then (#[], false) else
    let c := link[1][1]
    let c := if c.getNumArgs == 1 then c[0] else c
    if c.isIdent then (#[c.getId], false) else (c[1].getSepArgs.map (·.getId), true)

syntax chainProperty := ("[" ident,* "]") <|> ("(" term ")")

syntax (name := chainCompose) "#chain_compose " ident " : " ident " := " "[" chainLink,* "]"
  &" certificate " ident (" : " ident)? &" property " chainProperty : command

/-- Specialize the binders of a checked declaration against the already chosen systems.
The metas stand for the declaration's parameters and share constraints across the links. -/
private def composeOpen (e : Expr) : MetaM (Expr × Expr × Array (Expr × BinderInfo)) := do
  let (xs, bis, ty) ← forallMetaTelescope (← inferType e)
  return (mkAppN e xs, ty, xs.zip bis)

private def solveComposeInstances (xs : Array (Expr × BinderInfo)) : MetaM Unit := do
  for (x, bi) in xs do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType x)
      if let .some value ← trySynthInstance ty then
        unless ← isDefEq x value do throwError "#chain_compose: cannot assign instance {ty}"

private def composeMatch (name : Name) (actual expected : Expr) : MetaM Unit := do
  unless ← isDefEq actual expected do
    throwError "#chain_compose: {name} uses {actual}, expected {expected}"

private def composeInvariant (h : Expr) : MetaM (Expr × Expr) := do
  let_expr Veil.RelationalTransitionSystem.Invariant _ _ _ sys p := (← inferType h).consumeMData
    | throwError "#chain_compose: expected an invariant, got {← inferType h}"
  return (sys, p)

private def restriction? (sys : Expr) : Option (Expr × Expr) :=
  if sys.isAppOfArity ``VeilChain.restrict 5 then some (sys.getArg! 3, sys.getArg! 4) else none

private structure CheckedLink where
  name : Name
  sim : Bool
  proof : Expr
  source : Expr
  target : Expr
  args : Array Expr
  coupling : Option Name
  /-- `S with [C₁, …]`: the batches whose invariants together give the step's `J`. -/
  batches : Array Name := #[]

private def openCheckedLink (stx : Syntax) (source : Expr) :
    MetaM (CheckedLink × Array (Expr × BinderInfo)) := do
  let name := stx[0].getId
  let sim := (← getEnv).contains (name ++ `simulation)
  let constName := name ++ (if sim then `simulation else `covers)
  let (proof, ty, xs) ← composeOpen (← mkConstWithFreshMVarLevels constName)
  let (c, a) ← if sim then do
    let_expr VeilChain.Simulation _ _ _ _ _ _ c a _ _ _ := ty
      | throwError "#chain_compose: {constName} is not a simulation"
    pure (c, a)
  else do
    let_expr VeilChain.Covers _ _ _ _ _ _ c a _ := ty
      | throwError "#chain_compose: {constName} is not a covering"
    pure (c, a)
  composeMatch constName c source
  let (names, isList) := linkCouplings stx
  let coupling := if isList then none else names[0]?
  let batches := if isList then names else #[]
  return ({ name, sim, proof, source := c, target := a, args := xs.map (·.1), coupling, batches }, xs)

/-- The binders of a link's companion declarations start with the simulation or
covering's own parameter telescope. The remaining binders are proof inputs. -/
private def CheckedLink.atParams (link : CheckedLink) (n : Name) : MetaM Expr :=
  return mkAppN (← mkConstWithFreshMVarLevels (link.name ++ n)) link.args

private def composeProjection (h q : Expr) : MetaM Expr := do
  let (sys, p) ← composeInvariant h
  let weaken ← mkAppOptM ``VeilChain.invariant_weaken
    #[none, none, none, some sys, some p, some q, some h]
  let .forallE _ goal _ _ := ← inferType weaken
    | throwError "#chain_compose: expected the property projection type"
  let proof ← forallTelescope goal fun xs target => do
    let some haveProp := xs.back? | throwError "#chain_compose: missing property hypothesis"
    let proof ← VeilChain.Sim.projectPropertyFrom haveProp target
    mkLambdaFVars xs proof
  return mkApp weaken proof

private def CheckedLink.pull (link : CheckedLink) (h : Expr) (trusted : Bool) : MetaM Expr := do
  let (a, p) ← composeInvariant h
  let restricted ← if trusted then do
    let some (_, ta) := restriction? a | throwError "expected a restricted target system"
    pure (some (← link.atParams `TC, ta))
  else pure none
  let proof ← if link.sim then do
    let_expr VeilChain.Simulation _ _ _ _ _ _ _ _ _ _ j := ← inferType link.proof
      | throwError "expected a simulation"
    let coupling ← match link.coupling with
      | some name => do
        let (hJ, _, metas) ← composeOpen (← mkConstWithFreshMVarLevels name)
        let (c, q) ← composeInvariant hJ
        composeMatch name c link.source
        composeMatch name q j
        solveComposeInstances metas
        pure hJ
      | none =>
        if link.batches.isEmpty then mkAppM ``VeilChain.true_invariant #[link.source]
        else do
          -- The batches' invariants together, weakened to the step's `J`.
          let env ← getEnv
          let mut both ← mkAppM ``VeilChain.true_invariant #[link.source]
          for name in link.batches.reverse do
            let (hC, _, metas) ← composeOpen (← mkConstWithFreshMVarLevels name)
            let (c, _) ← composeInvariant hC
            composeMatch name c link.source
            solveComposeInstances metas
            both ← mkAppM ``VeilChain.invariant_and #[hC, both]
          let (_, p) ← composeInvariant both
          let ds := link.batches.map (batchConjunction env) |>.push (link.name ++ `J)
          let weaken ← mkAppOptM ``VeilChain.invariant_weaken
            #[none, none, none, some link.source, some p, some j, some both]
          let .forallE _ hpq _ _ := ← inferType weaken
            | throwError "#chain_compose: expected the coupling weakening"
          let pf ← forallTelescope hpq fun xs target => do
            let some h := xs.back? | throwError "#chain_compose: missing the batches' hypothesis"
            mkLambdaFVars xs (← conjProofFrom ds h target)
          pure (mkApp weaken pf)
    let sim ← if let some (tc, ta) := restricted then
        mkAppOptM ``VeilChain.Simulation.restrict #[none, none, none, none, none, none,
          some link.source, some link.target, none, none, none,
          some tc, some ta, some link.proof, some (← link.atParams `trusted)]
      else pure link.proof
    let coupling ← if let some (tc, _) := restricted then
        mkAppOptM ``VeilChain.invariant_restrict
          #[none, none, none, some link.source, some tc, some j, some coupling]
      else pure coupling
    let args := (← inferType sim).getAppArgs
    mkAppOptM ``VeilChain.sim_pullback
      (args.map some ++ #[some p, some sim, some coupling, some h])
  else do
    let covers ← if let some (tc, ta) := restricted then
        let args := (← inferType link.proof).getAppArgs
        mkAppOptM ``VeilChain.ghost_covers_restrict
          (args.extract 0 8 |>.map some |>.append #[some tc, some ta,
            some (← link.atParams `thErase), some (← link.atParams `erase),
            some (← link.atParams `ghost_theory), some (← link.atParams `ghost_init),
            some (← link.atParams `ghost_step), some (← link.atParams `trusted)])
      else pure link.proof
    let args := (← inferType covers).getAppArgs
    mkAppOptM ``VeilChain.ghost_pullback
      (args.extract 0 8 |>.map some |>.append #[some (← link.atParams `thErase), some (← link.atParams `erase),
        some p, some covers, some h])
  let (_, pulled) ← composeInvariant proof
  let transport ← link.atParams `propertyTransport
  let target ← link.atParams `sourceProperty
  let args := #[none, none, none, some link.source]
  if let some (tc, _) := restricted then
    mkAppOptM ``VeilChain.invariant_weaken_restrict
      (args ++ #[some tc, some pulled, some target, some proof, some transport])
  else
    mkAppOptM ``VeilChain.invariant_weaken (args ++ #[some pulled, some target, some proof, some transport])

private def composeClauses (mod : Veil.Module) (v : CertificateView) (clauses : Array Name) : MetaM Expr :=
  withLocalDeclD `θ₀ v.theory fun th => withLocalDeclD `σ₀ v.state fun s => do
    let mut body := Lean.mkConst ``True
    for c in clauses.reverse do
      let clause ← certificateApply (mod.name ++ c) v.args 2
      body := mkApp2 (mkConst ``And) (mkApp2 clause th s) body
    mkLambdaFVars #[th, s] body

/-- The checked composition and its refutation quantify over the same system parameters and
trusted-clause premise. -/
private def withCompositionConclusion (vars : Array Expr) (sys q : Expr) (v : CertificateView)
    (k : Array Expr → Expr → Option Expr → MetaM α) : MetaM α := do
  let result := mkAppN (mkConst ``Veil.RelationalTransitionSystem.Invariant) #[v.theory, v.state, v.label, sys, q]
  if v.trusted.isEmpty then return ← k vars result none
  let some (_, t) := restriction? v.sys | throwError "#chain_compose: expected a restricted initial system"
  let reached := mkAppN (mkConst ``Veil.RelationalTransitionSystem.reachable) #[v.theory, v.state, v.label, sys]
  let hTy ← withLocalDeclD `θ₀ v.theory fun th => withLocalDeclD `σ₀ v.state fun s => do
    mkForallFVars #[th, s] (← mkArrow (mkApp2 reached th s) (mkApp2 t th s).headBeta)
  withLocalDeclD `hT₀ hTy fun hT => k (vars.push hT) result (some hT)

private def checkedPropertyType (mod : Veil.Module) (clauses : Array Name) : MetaM Expr := do
  withCertificateSystem mod fun vars sys => do
    let v ← certificateView mod sys
    let q ← composeClauses mod v clauses
    withCompositionConclusion vars sys q v fun xs result _ => mkForallFVars xs result

elab "chain_target_type " m:ident " property " "[" cs:ident,+ "]" : term => do
  checkedPropertyType (← registeredCertificateModule m.getId) (cs.getElems.map (·.getId))

elab "direct_safety_type " m:ident : term => do
  let mod ← registeredCertificateModule m.getId
  let clauses := (mod.assertions.filter (·.kind matches .safety)).map (·.name)
  if clauses.isEmpty then throwError "{m.getId} has no safety clause"
  checkedPropertyType mod clauses

private def composeChecked (r mMod cert : Name) (hyp : Option Name) (clauses : Array Name)
    (links : Array Syntax) : CommandElabM Bool := do
  let mod ← liftCoreM <| registeredCertificateModule mMod
  let head ← hyp.mapM fun n => liftCoreM <| registeredCertificateModule n
  let build := withCertificateSystem mod fun vars sys => do
    let v ← certificateView mod sys
    let q ← composeClauses mod v clauses
    let trust := !v.trusted.isEmpty
    let withCertificate (k : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
      match head with
      | none => k vars (← mkConstWithFreshMVarLevels cert)
      | some head =>
        let ty ← withCertificateSystem head fun xs sys => do
          mkForallFVars xs (certificateType (← certificateView head sys))
        withLocalDeclD cert ty fun h => k (vars.push h) h
    withCertificate fun vars certExpr => do
      let mut atSystem := sys
      let mut parts := #[]
      let mut metas := #[]
      for link in links do
        let (part, new) ← openCheckedLink link atSystem
        atSystem := part.target
        parts := parts.push part
        metas := metas ++ new
      let (h, ty, new) ← composeOpen certExpr
      let_expr Veil.RelationalTransitionSystem.Invariant _ _ _ target _ := ty
        | throwError "#chain_compose: {cert} does not prove an invariant"
      composeMatch cert ((restriction? target).map Prod.fst |>.getD target) atSystem
      solveComposeInstances (metas ++ new)
      let mut proof := h
      if let some last := parts.back? then
        proof ← composeProjection proof (← last.atParams `targetProperty)
      for part in parts.reverse do
        try
          proof ← part.pull proof trust
        catch e =>
          throwError "#chain_compose: {part.name}: {e.toMessageData}"
      proof ← composeProjection proof q
      let (ty, val) ← withCompositionConclusion vars sys q v fun xs result hT => do
        let proof ← match hT with
          | some h => mkAppM ``VeilChain.invariant_of_restrict #[h, proof]
          | none => pure proof
        return (← mkForallFVars xs result, ← mkLambdaFVars xs proof)
      let (ty, val) ← (·, ·) <$> instantiateMVars ty <*> instantiateMVars val
      if ty.hasMVar || val.hasMVar then throwError "#chain_compose: unresolved parameters in {r}"
      addDecl (Declaration.thmDecl (mkTheoremValEx r [] ty val []))
  liftTermElabM do
    if hyp.isNone then
      build
      return true
    let saved ← Term.saveState
    try
      build
      return true
    catch _ =>
      saved.restore
      return false

register_option chain.requireCheckedComposition : Bool := {
  defValue := false
  descr := "require checked transport declarations for every link in the composition"
}

def elabChainComposeCore (stx : Syntax) (hbLit : TSyntax `num) : CommandElabM Unit := do
  let r := stx[1].getId
  let mMod := stx[3].getId
  let links := stx[6].getSepArgs
  let cert : Ident := ⟨stx[9]⟩
  -- `certificate h : M`: no certificate theorem, the theorem takes `M`'s certificate statement as the
  -- hypothesis `h` (the gate's dry run, before any certificate exists).
  let hyp : Option Name := if stx[10].isNone then none else some stx[10][1].getId
  -- The property: clauses of `V0` (`[p₁, …]`), or a term over its theory and state (`(fun th s => …)`).
  -- (The chosen alternative may sit one node down.)
  let prop := if stx[12].getNumArgs == 1 then stx[12][0] else stx[12]
  let given : Option Term := if prop[0].getAtomVal == "(" then some ⟨prop[1]⟩ else none
  let clauses : Array Ident := if given.isSome then #[] else prop[1].getSepArgs.map (⟨·⟩)
  if given.isNone && clauses.isEmpty then throwErrorAt stx[12] "#chain_compose: no property"
  let env ← getEnv
  let missing := links.find? (fun link => !env.contains (link[0].getId ++ `propertyTransport))
  if chain.requireCheckedComposition.get (← getOptions) then
    if let some link := missing then
      throwErrorAt link[0] "#chain_compose: missing checked {link[0].getId ++ `propertyTransport}"
    if hyp.isSome || given.isSome then
      throwError "#chain_compose: checked composition requires a certificate constant and named clauses"
  if given.isNone && missing.isNone then
    -- Preview retains the property-leaf diagnostics when the starting head still lacks a clause.
    let (full, _) ← liftTermElabM <| mkDeclName (← getCurrNamespace) {} r
    if ← composeChecked full mMod cert.getId hyp (clauses.map (·.getId)) links then return
  let sorts ← liftTermElabM <| moduleSorts mMod
  let q (m n : Name) : Ident := mkIdent (m ++ n)
  -- At `V0`'s instantiation, if it has one (`moduleView`): what a direct proof of `V0` proves.
  let view ← moduleView mMod
  let S := view.sortTerms
  let sortBinders := view.binders
  let state ← `($(q mMod `State) ($(q mMod `FieldAbstractType) $S*))
  let theory ← `($(q mMod `Theory) $S*)
  let sys ← `($(q mMod `relationalTransitionSystem) $S*)
  let base := view.allArgs
  let args := base ++ #[← `(Lean.Parser.Term.namedArgument| (ρ := $theory)),
    ← `(Lean.Parser.Term.namedArgument| (σ := $state)),
    ← `(Lean.Parser.Term.namedArgument| (χ := $(q mMod `FieldAbstractType) $S*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep := $(q mMod `instAbstractFieldRepresentation) $S*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep_lawful := $(q mMod `instLawfulAbstractFieldRepresentation) $S*))]
  let (th, s) := (mkIdent `θ₀, mkIdent `σ₀)
  let clauseAt (c : Ident) : Term := ⟨Syntax.node .none ``Lean.Parser.Term.app
    #[(q mMod c.getId).raw, mkNullNode (args.map (·.raw) ++ #[th.raw, s.raw])]⟩
  let body ← match given with
    | some p => `($p $th $s)
    | none => clauses.foldrM (init := ← `(True)) fun c acc => `($(clauseAt c) ∧ $acc)
  -- A step's or the certificate's theorem applied to its sorts, left to unification: one `_` per
  -- explicit binder of its statement as written (`..` would also fill the binders of the
  -- definitions it unfolds, `Covers`, `Invariant`).
  let applied (c : Name) : CommandElabM Term := do
    let some info := (← getEnv).find? c | throwError "#chain_compose: unknown {c}"
    let n ← liftTermElabM <| forallTelescope info.type fun xs _ => do
      xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let holes ← (List.replicate n.size ()).toArray.mapM fun _ => `(_)
    `(($(mkIdent c) $holes*))
  -- A step's obligation applied to its sorts only (its other explicit binders, a theory and a state,
  -- left as the `∀` the restricted links take).
  let appliedSorts (c : Name) : CommandElabM Term := do
    let some info := (← getEnv).find? c | throwError "#chain_compose: unknown {c}"
    let n ← liftTermElabM <| forallTelescope info.type fun xs _ => do
      xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit && (← inferType x).isType
    let holes ← (List.replicate n.size ()).toArray.mapM fun _ => `(_)
    `(($(mkIdent c) $holes*))
  -- `V0`'s trusted clauses: with any, the links compose on the systems restricted to them (each step's
  -- `trusted` obligation carries them across its maps), and the theorem assumes them on `V0`'s
  -- reachable states, which is what a direct proof of `V0` assumes.
  let trusted ← trustedClauses mMod
  -- What the property's leaves unfold: the predicate (`J`) of the certificate, when it is a coupling set,
  -- and of each coupling set a step is linked with.
  let mut propertyUnfolds : Array Ident := #[]
  for c in #[cert.getId] ++ links.filterMap (fun l => if l[1].isNone then none else some l[1][1].getId) do
    if env.contains (c ++ `J) then propertyUnfolds := propertyUnfolds.push (mkIdent (c ++ `J))
  -- The certificate, carried back through the steps, last first.
  let certBinder : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← match hyp with
    | none => pure #[]
    | some head => do
      pure #[← `(bracketedBinder| ($cert : chain_certificate_type $(mkIdent head)))]
  let mut proof ← match hyp with
    | none => applied cert.getId
    | some head => do
      let mod ← liftCoreM <| registeredCertificateModule head
      let n ← liftTermElabM <| withCertificateSystem mod fun vars _ => do
        return (← vars.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit).size
      let holes ← (List.replicate n ()).toArray.mapM fun _ => `(_)
      `(($cert $holes*))
  let prepared := given.isNone && !links.isEmpty &&
    links.all (fun link => env.contains (link[0].getId ++ `propertyTransport))
  if prepared then
    let post ← appliedSorts (links.back![0].getId ++ `targetProperty)
    proof ← `(VeilChain.invariant_weaken (Q := $post) $proof (by chain_project_property))
  for link in links.reverse do
    let step := link[0].getId
    -- The later links use the transported instance. The link itself still takes the source
    -- instance, which can be a TSeq over the same carrier with a different element type.
    if let some info := (step0Instances.getState env)[step]? then
      proof ← withStep0Instances info.entries proof
    if env.contains (step ++ `simulation) then
      let (names, isList) := linkCouplings link
      let hJ ← if names.isEmpty then `(fun _ _ _ => trivial)
        else if !isList then applied names[0]!
        else do
          -- The batches' invariants together, weakened to the step's `J`.
          let both ← names.foldrM (init := ← `(VeilChain.true_invariant _)) fun n acc => do
            `(VeilChain.invariant_and $(← applied n) $acc)
          let ds : Array Ident := names.map (fun n => mkIdent (batchConjunction env n)) |>.push (mkIdent (step ++ `J))
          let h := mkIdent `hbatches₀
          `(VeilChain.invariant_weaken $both (fun _ _ _ $h:ident => by chain_conj_assemble $h unfold [$ds,*]))
      if trusted.isEmpty then
        proof ← `(VeilChain.sim_pullback $(← applied (step ++ `simulation)) $hJ $proof)
      else
        proof ← `(VeilChain.sim_pullback
          (VeilChain.Simulation.restrict $(← applied (step ++ `simulation)) $(← appliedSorts (step ++ `trusted)))
          (VeilChain.invariant_restrict $hJ) $proof)
    else if env.contains (step ++ `covers) then
      if trusted.isEmpty then
        proof ← `(VeilChain.ghost_pullback $(← applied (step ++ `covers)) $proof)
      else
        proof ← `(VeilChain.ghost_pullback
          (VeilChain.ghost_covers_restrict _ _ $(← appliedSorts (step ++ `ghost_theory)) $(← appliedSorts (step ++ `ghost_init))
            $(← appliedSorts (step ++ `ghost_step)) $(← appliedSorts (step ++ `trusted)))
          $proof)
    else
      throwErrorAt link[0] "#chain_compose: {step} is neither a #chain_step nor a #chain_ghost"
    if prepared then
      let transport ← appliedSorts (step ++ `propertyTransport)
      proof ← if trusted.isEmpty then
        `(VeilChain.invariant_weaken $proof $transport)
      else
        `(VeilChain.invariant_weaken_restrict $proof $transport)
  let weaken ← if prepared then `(tactic| chain_project_property) else
    `(tactic| chain_property $(Syntax.mkStrLit s!"{r}/property") unfold [$propertyUnfolds,*])
  if trusted.isEmpty then
    elabCommand (← `(open Classical in theorem $(mkIdent r) $sortBinders* $certBinder* :
        ($sys).Invariant (fun $th $s => $body) := by
      chain_guard $(Syntax.mkStrLit s!"{r}/compose") $hbLit (
      exact VeilChain.invariant_weaken $proof (by $weaken:tactic))))
  else
    let tBody ← clauseConj mMod args trusted th s
    let hT := mkIdent `hT₀
    elabCommand (← `(open Classical in theorem $(mkIdent r) $sortBinders* $certBinder* :
        (∀ ($th : $theory) ($s : $state), ($sys).reachable $th $s → $tBody) →
          ($sys).Invariant (fun $th $s => $body) := by
      intro $hT:ident
      chain_guard $(Syntax.mkStrLit s!"{r}/compose") $hbLit (
      exact VeilChain.invariant_weaken (VeilChain.invariant_of_restrict $hT $proof)
        (by $weaken:tactic))))

register_option chain.parallel : Bool := {
  defValue := true
  descr := "elaborate a chain command's obligations in parallel (each a task, as many at once as the machine \
    has cores); false: one at a time"
}

register_option chain.only : String := {
  defValue := ""
  descr := "generate only these obligations of a chain command (comma-separated: action names, \
    `initializer`, `assumptions`, `ghost_theory`), and not the theorem assembling them: to re-check \
    some actions alone"
}

/-- Whether `chain.only` restricts the obligations. -/
def filtered : CommandElabM Bool := return chain.only.get (← getOptions) != ""

/-- Whether the obligation `name` is generated (`chain.only` unset, or listing it). -/
def wanted (name : String) : CommandElabM Bool := do
  let names := chain.only.get (← getOptions)
  return names == "" || (names.splitOn ",").any fun n => (n.replace " " "") == name

/-- The generated statements of a large model take more than the default heartbeats to elaborate
(their whnf of the transitions), and so does finishing a large proof term: they elaborate with no
heartbeat limit. Each proof gets the budget the user set back, through `chain_guard`, whose literal
argument is that budget, and its leaves and paths each get that budget. -/
def withStatementBudget (k : TSyntax `num → CommandElabM Unit) : CommandElabM Unit := do
  -- Attached tactics can refer to earlier local declarations by name. Finish
  -- that work once per command, before creating any timed obligations. Waiting
  -- inside chain_guard would serialize sibling actions in the same command.
  let _ ← IO.wait (← getEnv).checked
  let hb := maxHeartbeats.get (← getOptions)
  -- Unlimited: every proof runs inside `chain_guard`, with the user's budget per leaf and per path;
  -- what remains (the statement, and finishing the proof term) must not fail the theorem.
  let big := 0
  let saved ← getScope
  -- The obligations in parallel (`chain.parallel`, the default): a step takes about as long as its
  -- slowest obligation. Each leaf's heartbeats are its thread's and the solvers stop on their resource
  -- units. Each leaf has its own wall-clock budget. Nothing in an obligation may wait
  -- for the environment to be checked (`collectAxioms`, `env.constants`): that waits for every
  -- obligation before it, and runs them one at a time again.
  let parallel := chain.parallel.get (← getOptions)
  modifyScope fun sc => { sc with opts := (maxHeartbeats.set sc.opts big).setBool `Elab.async parallel }
  try k (Syntax.mkNumLit (toString hb))
  finally modifyScope fun sc => { sc with opts := saved.opts }

private def alignBeforeSimulation (r cMod aMod a b : Name) (h s' : Ident) (unfolds : Array Ident)
    (kindId : Ident) (sim : TSyntax `tactic) : CommandElabM (TSyntax `tactic) := do
  let q (m n : Name) := mkIdent (m ++ n)
  let env ← getEnv
  let defs := #[q cMod (a ++ `ext.tr), q aMod (b ++ `ext.tr), mkIdent (r ++ `tm), mkIdent (r ++ `α)] ++
    (#[q cMod `State.mk.injEq, q aMod `State.mk.injEq].filter (fun n => env.contains n.getId))
  let ls ← defs.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
  let norm ← `(tactic| simp (config := { failIfUnchanged := false }) only [$ls,*, ghostRelSimp,
    getFrom, setIn, readFrom, id_eq, Veil.FieldRepresentation.get, decide_eq_true_eq] at $h:ident ⊢)
  `(tactic| first
    | chain_align $(Syntax.mkStrLit s!"{r}/{a}") $h:ident $s':ident unfold [$unfolds,*] kind $kindId ($norm:tactic)
    | $sim:tactic)

set_option maxHeartbeats 400000 in
def elabChainStepCore (stx : Syntax) (hbLit : TSyntax `num) : CommandElabM Unit := do
  let r := stx[1].getId
  let cMod := stx[3].getId
  let aMod := stx[5].getId
  let kindId : Ident := if stx[7].isNone then mkIdent `generic else ⟨stx[7][1]⟩
  let exactMatch := kindId.getId == `abstract_type || kindId.getId == `edit_declarations
  let sortMap : Array (Name × Term) :=
    if stx[8].isNone then #[] else stx[8][1].getSepArgs.map fun e => (e[0].getId, ⟨e[2]⟩)
  let sId : Ident := ⟨stx[10]⟩
  let sBody : Term := ⟨stx[12]⟩
  let thMap? : Option (Ident × Term) :=
    if stx[13].isNone then none else some (⟨stx[13][1]⟩, ⟨stx[13][3]⟩)
  let coupling : Array Ident := if stx[14].isNone then #[] else stx[14][2].getSepArgs.map (⟨·⟩)
  let entries := stx[16].getArgs
  let cSorts ← liftTermElabM <| moduleSorts cMod
  let aSorts ← liftTermElabM <| moduleSorts aMod
  let savedInstances := (step0Instances.getState (← getEnv))[r]?
  let instanceMap ← match savedInstances with
    | some info => pure info
    | none => if kindId.getId == `rename_enums then pure {} else shareEnumInstances r cMod aMod cSorts aSorts
  for s in aSorts do
    unless cSorts.contains s || sortMap.any (·.1 == s) do
      throwError "#chain_step: the sort {s} of {aMod} is neither a sort of {cMod} nor given in `sort_map`"
  let cLabels ← liftTermElabM <| labels cMod
  let aFields ← stateFields aMod
  let q (m n : Name) : Ident := mkIdent (m ++ n)
  let cView ← if instanceMap.atInstantiation then some <$> moduleView cMod else pure none
  let cS := cView.map (·.keptSorts) |>.getD (cSorts.map mkIdent)
  let cTypes := cView.map (·.sortTerms) |>.getD (cSorts.map fun s => ⟨(mkIdent s).raw⟩)
  -- A.s sorts as types of C: the `sort_map` (an abstracted type's instance), else C's sort of
  -- the same name.
  let aS : Array Term ← if instanceMap.atInstantiation then (·.sortTerms) <$> moduleView aMod else
    aSorts.mapM fun s => do
      match sortMap.find? (·.1 == s) with
      | some (_, ty) => pure ty
      | none => `($(mkIdent s):ident)
  let sortBinders ← match cView with
    | some view => pure view.binders
    | none => do
      let sorts ← cS.flatMapM fun s => return #[← `(bracketedBinder| ($s:ident : Type)), ← `(bracketedBinder| [Inhabited $s])]
      pure (sorts ++ (← mergedInstBinders cMod aMod sortMap (instanceMap.entries.map (·.1))))
  let cState ← `($(q cMod `State) ($(q cMod `FieldAbstractType) $cTypes*))
  let aState ← `($(q aMod `State) ($(q aMod `FieldAbstractType) $aS*))
  let cTheory ← `($(q cMod `Theory) $cTypes*)
  let aTheory ← `($(q aMod `Theory) $aS*)
  let cSys ← `($(q cMod `relationalTransitionSystem) $cTypes*)
  let aSys ← withStep0Instances instanceMap.entries (← `($(q aMod `relationalTransitionSystem) $aS*))
  let rn (n : Name) : Ident := mkIdent (r ++ n)
  -- The maps.
  elabCommand (← `(open Classical in noncomputable def $(rn `α) $sortBinders* ($sId : $cState) : $aState := $sBody))
  let tmBody ← match thMap? with
    | some (thId, body) => `(fun ($thId : $cTheory) => ($body : $aTheory))
    | none => `(fun (_ : $cTheory) => ({} : $aTheory))
  elabCommand (← `(open Classical in noncomputable def $(rn `tm) $sortBinders* : $cTheory → $aTheory := $tmBody))
  if kindId.getId == `rename_enums then liftCoreM do
    -- Audit the shared transport declarations before launching the action proofs. Otherwise
    -- parallel leaves can all wait for their first lookup of the same local lemma's proof.
    let env ← getEnv
    for n in #[r ++ `α, r ++ `tm] do
      let _ ← Sim.sorried env n
    if let some ext ← getSimpExtension? `chain_step0 then
      for origin in (← ext.getTheorems).lemmaNames.toList do
        if let .decl n .. := origin then
          let _ ← Sim.sorried env n
  -- Extensionality of A's state.
  let (x, y) := (mkIdent `x₀, mkIdent `y₀)
  let extHyps ← aFields.mapM fun f => `(bracketedBinder| ($(mkIdent f) : $x.$(mkIdent f):ident = $y.$(mkIdent f):ident))
  elabCommand (← `(theorem $(rn `ext) $sortBinders* ($x $y : $aState) $extHyps* : $x = $y := by
    cases $x:ident; cases $y:ident; simp_all))
  -- The simulation leaves also use the extensionality theorem just generated.
  let _ ← IO.wait (← getEnv).checked
  -- The coupling clauses, at the canonical instantiation.
  let cArgs ← canonArgs cMod (cSorts.zip cTypes)
  let (th, s, s') := (mkIdent `θ₀, mkIdent `σ₀, mkIdent `σ₁)
  -- `C.c (named canonical arguments…) th s`, built as an application node.
  let clauseAt (c : Ident) : Term := ⟨Syntax.node .none ``Lean.Parser.Term.app
    #[(q cMod c.getId).raw, mkNullNode (cArgs.map (·.raw) ++ #[th.raw, s.raw])]⟩
  let jBody ← coupling.foldrM (init := ← `(True)) fun c acc => `($(clauseAt c) ∧ $acc)
  elabCommand (← `(open Classical in def $(rn `J) $sortBinders* ($th : $cTheory) ($s : $cState) : Prop := $jBody))
  -- What the solver closer unfolds: the maps, the coupling conjunction and its clauses.
  let unfolds : Array Ident := #[rn `α, rn `tm, rn `J] ++ coupling.map fun c => q cMod c.getId
  let α ← `($(rn `α) $cS*)
  let tm ← `($(rn `tm) $cS*)
  let J ← `($(rn `J) $cS*)
  -- The target's trusted clauses, which every version keeps (`inveil.chain` refuses a step that drops
  -- or edits one, or a field one reads): the maps carry them, `R.trusted`, what
  -- `VeilChain.Simulation.restrict` takes.
  let cTrusted ← trustedClauses cMod
  unless cTrusted.isEmpty do
    let tc ← clauseConj cMod cArgs cTrusted th s
    let ta ← withStep0Instances instanceMap.entries (← clauseConj aMod (← canonArgs aMod (aSorts.zip aS)) cTrusted th s)
    elabCommand (← `(open Classical in def $(rn `TC) $sortBinders* ($th : $cTheory) ($s : $cState) : Prop := $tc))
    elabCommand (← `(open Classical in def $(rn `TA) $sortBinders* ($th : $aTheory) ($s : $aState) : Prop := $ta))
    let hT := mkIdent `hT₀
    let tac ← trustedTactic hT (#[rn `TC, rn `TA, rn `α, rn `tm] ++ cTrusted.map (q cMod ·) ++ cTrusted.map (q aMod ·))
    if ← wanted "trusted" then elabCommand (← `(open Classical in theorem $(rn `trusted) $sortBinders*
        ($th : $cTheory) ($s : $cState) :
        ($cSys).assumptions $th → $(rn `TC) $cS* $th $s → $(rn `TA) $cS* ($tm $th) ($α $s) := by
      chain_guard $(Syntax.mkStrLit s!"{r}/trusted") $hbLit (
        intro _ $hT:ident
        $tac:tactic
        chain_report_closed $(Syntax.mkStrLit s!"{r}/trusted/T") "rfl")))
  if !stx[6].isNone && (← wanted "property") then
    let spec := stx[6][0]
    let aArgs ← canonArgs aMod (aSorts.zip aS)
    declareProperty (r ++ `sourceProperty) cMod sortBinders cTheory cState cArgs spec[2]
    declareProperty (r ++ `targetProperty) aMod sortBinders aTheory aState aArgs spec[6] instanceMap.entries
    let pulled ← `($(rn `targetProperty) $cS* ($tm $th) ($α $s) ∧ $J $th $s)
    let result ← `($pulled → $(rn `sourceProperty) $cS* $th $s)
    let result ← if cTrusted.isEmpty then pure result else `($(rn `TC) $cS* $th $s → $result)
    let stmt ← `(∀ ($th : $cTheory) ($s : $cState), ($cSys).assumptions $th → $result)
    let check ← if exactMatch then
        some <$> instanceProperties r cMod aMod (spec[2].getSepArgs.map (·.getId))
          (spec[6].getSepArgs.map (·.getId)) (!cTrusted.isEmpty)
      else pure none
    declarePropertyTransport r hbLit sortBinders stmt #[rn `J] check
  let h := mkIdent `h
  let unfoldC ← `(tactic| dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q cMod `Next):ident,
    $(q cMod `NextAct):ident] at $h:ident)
  -- Declaration edits and instantiated type abstractions preserve transitions on two generated State
  -- structures. Compare their constructor equalities fieldwise under the original binders
  -- and conditionals, before simulation enumerates paths or picks witnesses.
  let instantiated (label : String) (source target : Name) (post : Ident) : CommandElabM (TSyntax `tactic) := do
    let env ← getEnv
    let defs := #[q cMod source, q aMod target, rn `tm, rn `α] ++
      (#[q cMod `State.mk.injEq, q aMod `State.mk.injEq].filter (fun n => env.contains n.getId))
    let pre ← if post.getId == s.getId then `(tactic| skip) else `(tactic| cases $s:ident)
    let check ← instanceExact (← `($h:ident)) defs
    let key := Syntax.mkStrLit s!"{r}/{label}/instantiation"
    `(tactic| chain_report_closed $key "instantiation" by
      $pre:tactic
      cases $post:ident
      $check:tactic)
  -- The initializer.
  let ha := mkIdent `hassu₀
  let (sourceInit, targetInit) ← if exactMatch then
    pure (← `(tactic| skip), ← `(tactic| skip))
    else transitionPair cMod aMod `initializer `initializer h true
  let initTac ← if exactMatch then
      instantiated "initializer" `initializer.ext.tr `initializer.ext.tr s
    else `(tactic| (revert ha $h:ident; chain_sim $(Syntax.mkStrLit s!"{r}/initializer")
                      ext $(rn `ext) unfold [$unfolds,*] kind $kindId))
  if ← wanted "initializer" then elabCommand (← `(open Classical in theorem $(rn `sim_init) $sortBinders* ($th : $cTheory) ($s : $cState) :
      ($cSys).assumptions $th → ($cSys).init $th $s → ($aSys).init ($tm $th) ($α $s) := by
    chain_guard $(Syntax.mkStrLit s!"{r}/initializer") $hbLit (
    intro ha $h:ident
    dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q cMod `Init):ident] at $h:ident
    dsimp only [$(q aMod `relationalTransitionSystem):ident, $(q aMod `Init):ident]
    $sourceInit:tactic
    $targetInit:tactic
    $initTac:tactic)))
  -- The assumptions.
  let assuTac ← if exactMatch then
      `(tactic| chain_assu $(Syntax.mkStrLit s!"{r}/assumptions") unfold [$unfolds,*] instantiation)
    else if savedInstances.all (·.entries.isEmpty) && kindId.getId != `rename_enums then
      `(tactic| chain_assu $(Syntax.mkStrLit s!"{r}/assumptions") unfold [$unfolds,*])
    else do
      let mut laws := unfolds
      for m in #[cMod, aMod] do
        if let some mod := Veil.ModelChecker.Refinement.findExportedModule? (← getEnv) m then
          laws := laws.push (q m `Assumptions)
          laws := laws ++ (mod.assertions.filter (·.kind matches .assumption)).map (fun a => q m a.name)
      `(tactic| chain_assu $(Syntax.mkStrLit s!"{r}/assumptions") unfold [$laws,*] rename_enums)
  if ← wanted "assumptions" then elabCommand (← `(open Classical in theorem $(rn `sim_assumptions) $sortBinders* ($th : $cTheory) :
      ($cSys).assumptions $th → ($aSys).assumptions ($tm $th) := by
    chain_guard $(Syntax.mkStrLit s!"{r}/assumptions") $hbLit (
    dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q aMod `relationalTransitionSystem):ident]
    $assuTac:tactic)))
  -- One obligation per action label of C.
  for (a, arity) in cLabels do
    let some e := entries.find? (·[0].getId == a)
      | throwError "#chain_step: no action_map entry for {a}"
    let params := e[1].getArgs.map (⟨·⟩ : Syntax → Ident)
    unless params.size == arity do throwError "#chain_step: {a} takes {arity} parameters, the entry names {params.size}"
    let paramBinders ← params.mapM fun p => `(bracketedBinder| ($p))
    let picks : Array Ident := if e[2].isNone then #[] else e[2][1].getArgs.map (⟨·⟩)
    let tgt := e[4]
    let isStutter := tgt.getKind == `token.stutter || (tgt.isAtom && tgt.getAtomVal == "stutter") || tgt[0].isAtom
    if isStutter && !picks.isEmpty then throwError "#chain_step: {a}'s entry names picks but maps to a stutter"
    -- The abstract action, its label's arguments the terms; with picks, chosen on each path once the
    -- concrete step's picked values have their names (`chain_sim … picks`).
    let (sourceTr, targetTr) ← if isStutter then
      pure (← `(tactic| rw [$(q cMod (a ++ `ext ++ `derived_eq)):ident] at $h:ident), ← `(tactic| skip))
      else if exactMatch then
        pure (← `(tactic| rw [$(q cMod (a ++ `ext ++ `derived_eq)):ident] at $h:ident),
              ← `(tactic| rw [$(q aMod (tgt[0].getId ++ `ext ++ `derived_eq)):ident]))
      else transitionPair cMod aMod a tgt[0].getId h
    let chooseA : TSyntax `tactic ← if isStutter then `(tactic| skip) else
        let b := tgt[0].getId
        -- An argument reads the pre-state by the `state_map`'s name and the theory by the
        -- `theory_map`'s (`th` without one), as the maps do: each is bound to the obligation's
        -- `σ₀` / `θ₀` (a β-redex, gone at the `dsimp` below), unless the entry's own parameter or
        -- pick has the name. `σ₀` / `θ₀` still name them.
        let thId : Ident := (thMap?.map (·.1)).getD (mkIdent `th)
        let locals := params.map (·.getId) ++ picks.map (·.getId)
        let mentions (w : Syntax) (n : Name) : Bool :=
          (w.find? fun x => x.isIdent && x.getId.getRoot == n).isSome
        let ws ← tgt[1].getArgs.mapM fun (w : Syntax) => do
          let mut t : Term := ⟨w⟩
          if !locals.contains sId.getId && mentions w sId.getId then
            t ← `((fun ($sId : $cState) => $t) $s)
          if !locals.contains thId.getId && mentions w thId.getId then
            t ← `((fun ($thId : $cTheory) => $t) $th)
          pure t
        `(tactic| (refine ⟨$(q aMod (`Label ++ b)) $ws*, ?_⟩
                   dsimp only [$(q aMod `relationalTransitionSystem):ident, $(q aMod `Next):ident, $(q aMod `NextAct):ident]
                   $targetTr:tactic))
    let toA ← if isStutter then `(tactic| refine Or.inr ?_)
      else if picks.isEmpty then `(tactic| (refine Or.inl ?_; $chooseA:tactic))
      else `(tactic| refine Or.inl ?_)
    let lbl ← `($(q cMod (`Label ++ a)) $(params.map (⟨·.raw⟩ : Ident → Term))*)
    let mut sim ← if exactMatch then
        if isStutter || !picks.isEmpty then
          throwError "#chain_step: {a}: {kindId.getId} needs a mapped transition independent of source picks; use modify_action for a change of behavior"
        instantiated a.toString (a ++ `ext.tr) (tgt[0].getId ++ `ext.tr) s'
      else if picks.isEmpty then
        `(tactic| (revert ha hJ $h:ident; chain_sim $(Syntax.mkStrLit s!"{r}/{a}") ext $(rn `ext) unfold [$unfolds,*] kind $kindId))
      else
        `(tactic| (revert ha hJ $h:ident; chain_sim $(Syntax.mkStrLit s!"{r}/{a}") ext $(rn `ext) unfold [$unfolds,*] kind $kindId
                    picks [$picks,*] enter ($chooseA:tactic)))
    if !stx[7].isNone && !stx[7][2].isNone && !isStutter && picks.isEmpty &&
        (kindId.getId == `modify_action || kindId.getId == `delete_field) then
      sim ← alignBeforeSimulation r cMod aMod a tgt[0].getId h s' unfolds kindId sim
    if ← wanted a.toString then elabCommand (← `(open Classical in theorem $(rn (Name.mkSimple s!"sim_{a}")) $sortBinders* $paramBinders*
        ($th : $cTheory) ($s $s' : $cState) :
        ($cSys).assumptions $th → $J $th $s → ($cSys).tr $th $s $lbl $s' →
          ($aSys).next ($tm $th) ($α $s) ($α $s') ∨ $α $s = $α $s' := by
      chain_guard $(Syntax.mkStrLit s!"{r}/{a}") $hbLit (
      intro ha hJ $h:ident
      $unfoldC:tactic
      $sourceTr:tactic
      dsimp only [$(rn `J):ident] at hJ
      $toA:tactic
      $sim:tactic)))
  -- The simulation, from the obligations: what `VeilChain.sim_covers` takes.
  let (thN, sN, s'N) := (mkIdent `θ₀, mkIdent `σ₀, mkIdent `σ₁)
  let (hA, hJ, hS, lblI) := (mkIdent `hassu₀, mkIdent `hcoup₀, mkIdent `hstep₀, mkIdent `ℓ₀)
  let stepCases ← cLabels.mapM fun (a, arity) => do
    let holes ← (List.replicate arity ()).toArray.mapM fun _ => `(_)
    `(tactic| case $(mkIdent a):ident => exact $(rn (Name.mkSimple s!"sim_{a}")) $cS* $holes* $thN $sN $s'N $hA $hJ $hS)
  unless ← filtered do elabCommand (← `(open Classical in theorem $(rn `simulation) $sortBinders* :
      VeilChain.Simulation ($cSys) ($aSys) ($tm) (fun _ => $α) ($J) :=
    { assumptions := fun $thN $hA => $(rn `sim_assumptions) $cS* $thN $hA
      init := fun $thN $sN $hA $hS => $(rn `sim_init) $cS* $thN $sN $hA $hS
      step := fun $thN $sN $lblI $s'N $hA $hJ $hS => by
        cases $lblI:ident
        $[$stepCases:tactic]* }))

/-! ## `#chain_ghost`: an `add_ghost` step

    #chain_ghost R : C => A
      ghost_theory th => { … }      -- optional: the ghost version's theory from the original's

`A` is `C` with ghost state (fields, and possibly immutables and assumptions over them). The
command declares, under `R`:
- `R.erase` (the original fields of a ghost state) and `R.thErase` (the original immutables);
- `R.thGhost`: a ghost theory from an original one (`ghost_theory`, by default the original's
  immutables, field by field);
- `R.ext`: extensionality of `C`'s state (the erased post-state's leaves);
- `R.ghost_theory`, `R.ghost_init` and `R.ghost_<a>` per action of `C`: the premises of
  `VeilChain.ghost_covers`, by `chain_assu` and `chain_ghost`. The leaves are the guards,
  the conditions of any new picks, and the erased fields of the ghost step's own post-state;
- `R.covers`: the covering of `C` by `A`, from `VeilChain.ghost_covers`.
-/

syntax (name := chainGhostStep) "#chain_ghost " ident " : " ident " => " ident
  (chainPreserve)? (" ghost_theory " ident " => " term)? : command

def elabChainGhostCore (stx : Syntax) (hbLit : TSyntax `num) : CommandElabM Unit := do
  let r := stx[1].getId
  let cMod := stx[3].getId
  let aMod := stx[5].getId
  let gth? : Option (Ident × Term) := if stx[7].isNone then none else some (⟨stx[7][1]⟩, ⟨stx[7][3]⟩)
  let cSorts ← liftTermElabM <| moduleSorts cMod
  let aSorts ← liftTermElabM <| moduleSorts aMod
  let enumInstances ← shareEnumInstances r cMod aMod cSorts aSorts
  unless cSorts == aSorts do throwError "#chain_ghost: the ghost version has the original's sorts only"
  let cLabels ← liftTermElabM <| labels cMod
  let cFields ← stateFields cMod
  let env ← getEnv
  let cThFields := getStructureFields env (cMod ++ `Theory)
  let aThFields := getStructureFields env (aMod ++ `Theory)
  let q (m n : Name) : Ident := mkIdent (m ++ n)
  let rn (n : Name) : Ident := mkIdent (r ++ n)
  let cS := cSorts.map mkIdent
  let sortBinders ← cS.flatMapM fun s => return #[← `(bracketedBinder| ($s:ident : Type)), ← `(bracketedBinder| [Inhabited $s])]
  let sortBinders := sortBinders ++ (← mergedInstBinders cMod aMod #[] (enumInstances.entries.map (·.1)))
  let cState ← `($(q cMod `State) ($(q cMod `FieldAbstractType) $cS*))
  let aState ← `($(q aMod `State) ($(q aMod `FieldAbstractType) $cS*))
  let cTheory ← `($(q cMod `Theory) $cS*)
  let aTheory ← `($(q aMod `Theory) $cS*)
  let cSys ← `($(q cMod `relationalTransitionSystem) $cS*)
  let aSys ← withStep0Instances enumInstances.entries (← `($(q aMod `relationalTransitionSystem) $cS*))
  let (sA, th, x, y) := (mkIdent `τ₀, mkIdent `θ₀, mkIdent `x₀, mkIdent `y₀)
  let structOf (fields : Array Name) (src : Ident) : CommandElabM Term := do
    let fs ← fields.mapM fun f => `(Lean.Parser.Term.structInstField| $(mkIdent f):ident := $src.$(mkIdent f):ident)
    `({ $[$fs:structInstField],* })
  elabCommand (← `(open Classical in noncomputable def $(rn `erase) $sortBinders* ($sA : $aState) : $cState :=
    $(← structOf cFields sA)))
  elabCommand (← `(open Classical in noncomputable def $(rn `thErase) $sortBinders* ($th : $aTheory) : $cTheory :=
    $(← structOf cThFields th)))
  let gthBody ← match gth? with
    | some (i, b) => `(fun ($i : $cTheory) => ($b : $aTheory))
    | none =>
      for f in aThFields do
        unless cThFields.contains f do
          throwError "#chain_ghost: the ghost immutable {f} needs a `ghost_theory`"
      `(fun ($th : $cTheory) => $(← structOf aThFields th))
  elabCommand (← `(open Classical in noncomputable def $(rn `thGhost) $sortBinders* : $cTheory → $aTheory := $gthBody))
  let extHyps ← cFields.mapM fun f => `(bracketedBinder| ($(mkIdent f) : $x.$(mkIdent f):ident = $y.$(mkIdent f):ident))
  elabCommand (← `(theorem $(rn `ext) $sortBinders* ($x $y : $cState) $extHyps* : $x = $y := by
    cases $x:ident; cases $y:ident; simp_all))
  -- The ghost proofs share the extensionality theorem above.
  let _ ← IO.wait (← getEnv).checked
  let unfolds : Array Ident := #[rn `erase, rn `thErase, rn `thGhost]
  let erase ← `($(rn `erase) $cS*)
  let thErase ← `($(rn `thErase) $cS*)
  -- The theory: every original theory extends to a ghost one.
  if ← wanted "ghost_theory" then elabCommand (← `(open Classical in theorem $(rn `ghost_theory) $sortBinders* ($th : $cTheory) :
      ($cSys).assumptions $th → ∃ th', $thErase th' = $th ∧ ($aSys).assumptions th' := by
    chain_guard $(Syntax.mkStrLit s!"{r}/ghost_theory") $hbLit (
    intro h
    refine ⟨$(rn `thGhost) $cS* $th, ?_, ?_⟩
    · cases $th:ident; rfl
    · revert h
      dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q aMod `relationalTransitionSystem):ident]
      chain_assu $(Syntax.mkStrLit s!"{r}/ghost_theory") unfold [$unfolds,*])))
  -- The initializer.
  let ghostH : Ident ← `(ident| h)
  let (sourceInit, targetInit) ← transitionPair cMod aMod `initializer `initializer ghostH true
  let th' := mkIdent `θ₁
  let (s, s', lbl) := (mkIdent `σ₀, mkIdent `σ₁, mkIdent `ℓ₀)
  if ← wanted "initializer" then elabCommand (← `(open Classical in theorem $(rn `ghost_init) $sortBinders* ($th' : $aTheory) ($s : $cState) :
      ($aSys).assumptions $th' → ($cSys).init ($thErase $th') $s →
        ∃ sA, $erase sA = $s ∧ ($aSys).init $th' sA := by
    chain_guard $(Syntax.mkStrLit s!"{r}/initializer") $hbLit (
    intro ha h
    dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q cMod `Init):ident] at h
    $sourceInit:tactic
    revert ha h
    chain_ghost $(Syntax.mkStrLit s!"{r}/initializer") ext $(rn `ext) unfold [$unfolds,*]
      enter (apply VeilChain.Sim.ghostInit)
      prep (dsimp only [$(q aMod `relationalTransitionSystem):ident]
            delta $(q aMod `Init):ident
            dsimp (config := { eta := false, failIfUnchanged := false }) only
            $targetInit:tactic))))
  -- One obligation per action of C, to the ghost version's action of the same name.
  for (a, arity) in cLabels do
    let params := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"p{i}")
    let paramBinders ← params.mapM fun p => `(bracketedBinder| ($p))
    let ps : Array Term := params.map (⟨·.raw⟩)
    let (sourceTr, targetTr) ← transitionPair cMod aMod a a ghostH
    if ← wanted a.toString then elabCommand (← `(open Classical in theorem $(rn (Name.mkSimple s!"ghost_{a}")) $sortBinders* $paramBinders*
        ($th' : $aTheory) ($sA : $aState) ($s' : $cState) :
        ($aSys).assumptions $th' → ($cSys).tr ($thErase $th') ($erase $sA) ($(q cMod (`Label ++ a)) $ps*) $s' →
          ∃ sA', $erase sA' = $s' ∧ ($aSys).next $th' $sA sA' := by
      chain_guard $(Syntax.mkStrLit s!"{r}/{a}") $hbLit (
      intro ha h
      dsimp only [$(q cMod `relationalTransitionSystem):ident, $(q cMod `Next):ident, $(q cMod `NextAct):ident] at h
      $sourceTr:tactic
      revert ha h
      chain_ghost $(Syntax.mkStrLit s!"{r}/{a}") ext $(rn `ext) unfold [$unfolds,*]
        enter (apply VeilChain.Sim.ghostAction ($(q aMod (`Label ++ a)) $ps*))
        prep (dsimp only [$(q aMod `relationalTransitionSystem):ident]
              delta $(q aMod `Next):ident $(q aMod `NextAct):ident
              dsimp (config := { eta := false, failIfUnchanged := false }) only
              $targetTr:tactic))))
  -- The covering.
  let (hA, hS) := (mkIdent `hassu₀, mkIdent `hstep₀)
  let stepCases ← cLabels.mapM fun (a, arity) => do
    let holes ← (List.replicate arity ()).toArray.mapM fun _ => `(_)
    `(tactic| case $(mkIdent a):ident => exact $(rn (Name.mkSimple s!"ghost_{a}")) $cS* $holes* $th' $sA $s' $hA $hS)
  -- The step premise of `VeilChain.ghost_covers`, by action: also what `ghost_covers_restrict` takes.
  unless ← filtered do elabCommand (← `(open Classical in theorem $(rn `ghost_step) $sortBinders* :
      ∀ ($th' : $aTheory) ($sA : $aState) $lbl ($s' : $cState), ($aSys).assumptions $th' →
        ($cSys).tr ($thErase $th') ($erase $sA) $lbl $s' → ∃ sA', $erase sA' = $s' ∧ ($aSys).next $th' $sA sA' :=
    fun $th' $sA $lbl $s' $hA $hS => by
      cases $lbl:ident
      $[$stepCases:tactic]*))
  unless ← filtered do elabCommand (← `(open Classical in theorem $(rn `covers) $sortBinders* :
      VeilChain.Covers ($cSys) ($aSys) (fun th s th' sA => $thErase th' = th ∧ $erase sA = s) :=
    VeilChain.ghost_covers $thErase $erase ($(rn `ghost_theory) $cS*) ($(rn `ghost_init) $cS*)
      ($(rn `ghost_step) $cS*)))
  -- The target's trusted clauses (kept by every version): the ghost state carries them, `R.trusted`,
  -- what `VeilChain.ghost_covers_restrict` takes.
  let cTrusted ← trustedClauses cMod
  unless cTrusted.isEmpty do
    let args ← canonArgs cMod (cSorts.zip (cS.map fun i => (⟨i.raw⟩ : Term)))
    let aArgs ← canonArgs aMod (cSorts.zip (cS.map fun i => (⟨i.raw⟩ : Term)))
    elabCommand (← `(open Classical in def $(rn `TC) $sortBinders* ($th : $cTheory) ($s : $cState) : Prop :=
      $(← clauseConj cMod args cTrusted th s)))
    let ta ← withStep0Instances enumInstances.entries (← clauseConj aMod aArgs cTrusted th' sA)
    elabCommand (← `(open Classical in def $(rn `TA) $sortBinders* ($th' : $aTheory) ($sA : $aState) : Prop := $ta))
    let hT := mkIdent `hT₀
    let tac ← trustedTactic hT (#[rn `TC, rn `TA] ++ unfolds ++ cTrusted.map (q cMod ·) ++ cTrusted.map (q aMod ·))
    if ← wanted "trusted" then elabCommand (← `(open Classical in theorem $(rn `trusted) $sortBinders*
        ($th' : $aTheory) ($sA : $aState) :
        ($aSys).assumptions $th' → $(rn `TC) $cS* ($thErase $th') ($erase $sA) → $(rn `TA) $cS* $th' $sA := by
      chain_guard $(Syntax.mkStrLit s!"{r}/trusted") $hbLit (
        intro _ $hT:ident
        $tac:tactic
        chain_report_closed $(Syntax.mkStrLit s!"{r}/trusted/T") "rfl")))
  if !stx[6].isNone && (← wanted "property") then
    let spec := stx[6][0]
    let sorts := cSorts.zip (cS.map fun i => (⟨i.raw⟩ : Term))
    declareProperty (r ++ `sourceProperty) cMod sortBinders cTheory cState (← canonArgs cMod sorts) spec[2]
    declareProperty (r ++ `targetProperty) aMod sortBinders aTheory aState (← canonArgs aMod sorts) spec[6]
      enumInstances.entries
    let pulled ← `(∃ newTheory newState,
      $thErase newTheory = $th ∧ $erase newState = $s ∧ $(rn `targetProperty) $cS* newTheory newState)
    let result ← `($pulled → $(rn `sourceProperty) $cS* $th $s)
    let result ← if cTrusted.isEmpty then pure result else `($(rn `TC) $cS* $th $s → $result)
    let stmt ← `(∀ ($th : $cTheory) ($s : $cState), ($cSys).assumptions $th → $result)
    declarePropertyTransport r hbLit sortBinders stmt


/-! ## `#chain_invariant`: a set of clauses, inductive on its own

    #chain_invariant NAME : M [c₁, c₂]

Declares `NAME.J` (the clauses' conjunction at the canonical instantiation), one obligation per
action of `M` and for its initializer (by `chain_inv`: each clause after the step is a leaf for the
solver, from the clauses before it), and `NAME : (M.relationalTransitionSystem …).Invariant NAME.J`,
by Veil's `invariant_of_inductive`. This is how a coupling set (`coupled_by` of a step out of `M`)
gets the invariance `VeilChain.sim_covers` takes: no other clause and no other version is a
premise.

    #chain_invariant NAME : M [c₁, c₂] after [A₁, A₂]

A batch on top of proved ones (`A₁ …`, each a `#chain_invariant` of `M`): its leaves also have the
earlier batches' clauses at the pre-state. It declares `NAME.Jall`, the conjunction of the earlier
batches' clauses (all of them, through their own `after`) and its own, without repeats, and proves
`NAME : (…).Invariant NAME.Jall` from the earlier batches' theorems and its own obligations
(`VeilChain.invariant_of_relative`). Without `after`, the command means what it always has.
-/

/-- The clauses (their names in `mMod`) of an earlier batch's conjunction, in order. -/
def batchClauses (mMod a : Name) : TermElabM (Array Name) := do
  let n := batchConjunction (← getEnv) a
  let some v := (← getConstInfo n).value? | throwError "#chain_invariant: {n} is not a definition"
  lambdaTelescope v fun _ body => do
    let mut out := #[]
    let mut pending := #[body]
    while let some e := pending.back? do
      pending := pending.pop
      if e.isAppOfArity ``And 2 then
        pending := pending.push (e.getArg! 1) |>.push (e.getArg! 0)
      else if let some c := e.getAppFn.constName? then
        unless c == ``True do
          unless mMod.isPrefixOf c do throwError "#chain_invariant: {a} has a clause {c} of another module"
          out := out.push (c.replacePrefix mMod .anonymous)
    return out

syntax (name := chainInvariant) "#chain_invariant " ident " : " ident " [" ident,* "]"
  (&" after " "[" ident,* "]")? : command

def elabChainInvariantCore (stx : Syntax) (hbLit : TSyntax `num) : CommandElabM Unit := do
  let r := stx[1].getId
  let mMod := stx[3].getId
  let clauses : Array Ident := stx[5].getSepArgs.map (⟨·⟩)
  let deps : Array Name := if stx[7].isNone then #[] else stx[7][2].getSepArgs.map (·.getId)
  let sorts ← liftTermElabM <| moduleSorts mMod
  let labs ← liftTermElabM <| labels mMod
  let q (m n : Name) : Ident := mkIdent (m ++ n)
  let rn (n : Name) : Ident := mkIdent (r ++ n)
  let S := sorts.map mkIdent
  let sortBinders ← S.flatMapM fun s => return #[← `(bracketedBinder| ($s:ident : Type)), ← `(bracketedBinder| [Inhabited $s])]
  let sortBinders := sortBinders ++ (← mergedInstBinders mMod mMod #[])
  let state ← `($(q mMod `State) ($(q mMod `FieldAbstractType) $S*))
  let theory ← `($(q mMod `Theory) $S*)
  let sys ← `($(q mMod `relationalTransitionSystem) $S*)
  let named := S.map fun s => (s, s)
  let base ← named.mapM fun (n, v) => `(Lean.Parser.Term.namedArgument| ($n := $v))
  let args := base ++ #[← `(Lean.Parser.Term.namedArgument| (ρ := $theory)),
    ← `(Lean.Parser.Term.namedArgument| (σ := $state)),
    ← `(Lean.Parser.Term.namedArgument| (χ := $(q mMod `FieldAbstractType) $S*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep := $(q mMod `instAbstractFieldRepresentation) $S*)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep_lawful := $(q mMod `instLawfulAbstractFieldRepresentation) $S*))]
  let (th, s, s') := (mkIdent `θ₀, mkIdent `σ₀, mkIdent `σ₁)
  let clauseAt (c : Ident) (st : Ident) : Term := ⟨Syntax.node .none ``Lean.Parser.Term.app
    #[(q mMod c.getId).raw, mkNullNode (args.map (·.raw) ++ #[th.raw, st.raw])]⟩
  let body ← clauses.foldrM (init := ← `(True)) fun c acc => `($(clauseAt c s) ∧ $acc)
  elabCommand (← `(open Classical in def $(rn `J) $sortBinders* ($th : $theory) ($s : $state) : Prop := $body))
  let J ← `($(rn `J) $S*)
  -- On top of earlier batches: their clauses (through their own `after`) and this batch's, once each,
  -- are the leaves' premises at the pre-state (`NAME.Jall`), and the invariant the theorem states.
  let depClauses ← liftTermElabM <| deps.flatMapM (batchClauses mMod)
  let flat := (depClauses ++ clauses.map (·.getId)).foldl (fun acc c => if acc.contains c then acc else acc.push c) #[]
  if !deps.isEmpty then
    let allBody ← flat.foldrM (init := ← `(True)) fun c acc => `($(clauseAt (mkIdent c) s) ∧ $acc)
    elabCommand (← `(open Classical in def $(rn `Jall) $sortBinders* ($th : $theory) ($s : $state) : Prop := $allBody))
  let pre : Ident := if deps.isEmpty then rn `J else rn `Jall
  let Pre ← `($pre $S*)
  let unfolds : Array Ident := #[rn `J] ++ (if deps.isEmpty then #[] else #[rn `Jall]) ++
    flat.map fun c => q mMod c
  if ← wanted "initializer" then elabCommand (← `(open Classical in theorem $(rn `inv_init) $sortBinders* ($th : $theory) ($s : $state) :
      ($sys).assumptions $th → ($sys).init $th $s → $J $th $s := by
    chain_guard $(Syntax.mkStrLit s!"{r}/initializer") $hbLit (
    intro ha h
    dsimp only [$(q mMod `relationalTransitionSystem):ident, $(q mMod `Init):ident] at h
    revert ha h
    chain_inv $(Syntax.mkStrLit s!"{r}/initializer") unfold [$unfolds,*])))
  for (a, arity) in labs do
    let params := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"p{i}")
    let paramBinders ← params.mapM fun p => `(bracketedBinder| ($p))
    let ps : Array Term := params.map (⟨·.raw⟩)
    if ← wanted a.toString then elabCommand (← `(open Classical in theorem $(rn (Name.mkSimple s!"inv_{a}")) $sortBinders* $paramBinders*
        ($th : $theory) ($s $s' : $state) :
        ($sys).assumptions $th → $Pre $th $s → ($sys).tr $th $s ($(q mMod (`Label ++ a)) $ps*) $s' → $J $th $s' := by
      chain_guard $(Syntax.mkStrLit s!"{r}/{a}") $hbLit (
      intro ha hJ h
      dsimp only [$(q mMod `relationalTransitionSystem):ident, $(q mMod `Next):ident, $(q mMod `NextAct):ident] at h
      rw [$(q mMod (a ++ `ext ++ `derived_eq)):ident] at h
      dsimp only [$pre:ident] at hJ
      revert ha hJ h
      chain_inv $(Syntax.mkStrLit s!"{r}/{a}") unfold [$unfolds,*])))
  let (hA, hJ, hS, lbl) := (mkIdent `hassu₀, mkIdent `hcoup₀, mkIdent `hstep₀, mkIdent `ℓ₀)
  let stepCases ← labs.mapM fun (a, arity) => do
    let holes ← (List.replicate arity ()).toArray.mapM fun _ => `(_)
    `(tactic| case $(mkIdent a):ident => exact $(rn (Name.mkSimple s!"inv_{a}")) $S* $holes* $th $s $s' $hA $hJ $hS)
  if deps.isEmpty then
    unless ← filtered do elabCommand (← `(open Classical in theorem $(mkIdent r) $sortBinders* : ($sys).Invariant $J :=
      Veil.RelationalTransitionSystem.invariant_of_inductive (fun $th $s $hA $hS => $(rn `inv_init) $S* $th $s $hA $hS)
        (fun $th $s $lbl $s' $hA $hJ $hS => by
          cases $lbl:ident
          $[$stepCases:tactic]*)))
  else
    -- The earlier batches' invariants together, then this batch relative to them.
    let env ← getEnv
    let hI ← deps.foldrM (init := ← `(VeilChain.true_invariant ($sys))) fun a acc =>
      `(VeilChain.invariant_and ($(mkIdent a) $S*) $acc)
    let defs : Array Ident := #[rn `J, rn `Jall] ++ deps.map fun a => mkIdent (batchConjunction env a)
    let (hQ, hD, hQD) := (mkIdent `hown₀, mkIdent `hdeps₀, mkIdent `hboth₀)
    unless ← filtered do elabCommand (← `(open Classical in theorem $(mkIdent r) $sortBinders* : ($sys).Invariant $Pre := by
      refine VeilChain.invariant_weaken (VeilChain.invariant_of_relative $hI
        (fun $th $s $hA $hS => $(rn `inv_init) $S* $th $s $hA $hS) ?_) ?_
      · intro $th $s $lbl $s' $hA $hQ $hD $hS
        have $hQD := And.intro $hQ $hD
        have $hJ : $Pre $th $s := by chain_conj_assemble $hQD unfold [$defs,*]
        cases $lbl:ident
        $[$stepCases:tactic]*
      · intro $th $s _ $hQD
        chain_conj_assemble $hQD unfold [$defs,*]))

end VeilChain.Step

namespace VeilChain.Step
@[command_elab chainStep] def elabChainStep : Lean.Elab.Command.CommandElab := fun stx =>
  do Lean.Elab.Command.liftCoreM VeilChain.Sim.recordStepModule; withStatementBudget fun hb => elabChainStepCore stx hb
end VeilChain.Step

namespace VeilChain.Step
@[command_elab chainGhostStep] def elabChainGhost : Lean.Elab.Command.CommandElab := fun stx =>
  do Lean.Elab.Command.liftCoreM VeilChain.Sim.recordStepModule; withStatementBudget fun hb => elabChainGhostCore stx hb
end VeilChain.Step

namespace VeilChain.Step
@[command_elab chainInvariant] def elabChainInvariant : Lean.Elab.Command.CommandElab := fun stx =>
  withStatementBudget fun hb => elabChainInvariantCore stx hb
end VeilChain.Step

namespace VeilChain.Step
@[command_elab chainCompose] def elabChainCompose : Lean.Elab.Command.CommandElab := fun stx =>
  withStatementBudget fun hb => elabChainComposeCore stx hb
end VeilChain.Step

namespace VeilChain.Step
@[command_elab chainNoThrow] def elabChainNoThrow : Lean.Elab.Command.CommandElab := fun stx =>
  withStatementBudget fun hb => elabChainNoThrowCore stx hb
end VeilChain.Step

