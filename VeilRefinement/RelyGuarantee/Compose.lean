import VeilHarness
import VeilRefinement.Symbolic

/-!
Composition of a rely–guarantee split into the protected model's own
verification conditions.

Veil generates, for each action `A`, `A.ext.wp_local_eq.pred`: the action's
weakest precondition as a function of an arbitrary postcondition, over the
state with plain function fields, for any sorts. `veil_apply_local_wp` turns
the VC "A preserves clause c" into `pred … c th st`. A fact about the action's
steps is `pred … (fun _ _ t => R s t) th s`, and the VC follows from it by
monotonicity of `pred` in the postcondition.

The driver writes every command of this module from a decomposition spec; an
agent's source holds none. Each prints one line of JSON, `{"kind": "rg_…"}`.

* `#rg_begin M [s, …] [A, …]`: the model's sorts and their instances, as
  `variable`s; an error unless `s, …` are its sorts and `A, …` its actions,
  each once.
* `#rg_view V view of M [f, …]`: the structure `V` of the fields `f, …` of the
  model's state, and `view`, the projection.
* `#rg_clauses P of M on V [c, …]`: `P th x`, the conjunction of the model's
  clauses `c, …` read on `x : V` (`V` a view, or `State`: the whole state). A
  clause that mentions a field `V` lacks is an error. `#rg_assumptions P of M`:
  the model's assumptions on `th`.
* `#rg_mono A of M` and `#rg_and A of M`: monotonicity and conjunctivity of `A`'s `pred`.
* `#rg_clauses P of M on State [] all`: every clause, in the model's order.
* `#rg_lemma n : T := p`: the theorem `n : T`, proved by the declaration `p`.
  `#rg_cover n of M for A : post := p` and `#rg_smt_cover n of M for A [d, …] : post`:
  the same for the cover lemma of action `A` (`coverStatement`), of which the
  driver writes the postcondition only.
  `#rg_smt_lemma n of M [d, …] : T`: `T` with `d, …` unfolded, sent to the
  solver as a VC is (without, then with, finite model finding, under the run's
  limits); on `unsat`, the axiom `n : T`, registered as an SMT VC axiom is
  (`registerSmtVCAxiom`), so that the audit of attached proofs admits and
  reports it. A lemma that fails is reported and not declared. The command
  states the obligation; `#rg_solve`, after the obligations, attempts those
  stated since the last one at once, and concludes them in their order.
* `#rg_vc A c of M post Q cover C [l, …] := t`: the attached proof of the VC
  "A preserves c", if `l, …` are all declared and the proof checks; otherwise
  the VC is left to its own dischargers, and the report says why.
-/

namespace InVeil.RelyGuarantee.Compose
open Lean Elab Command Term Meta Veil
open Veil.ModelChecker.Refinement.Symbolic

private def report (kind : String) (fields : List (String × Json)) : CommandElabM Unit :=
  IO.println (Json.mkObj (("kind", Json.str kind) :: fields)).compress

register_option inveil.rg.progressFile : String := {
  defValue := ""
  descr := "Internal progress file for component proof checks" }

private def saveProgress (path phase : String) (fields : List (String × Json) := []) : IO Unit := do
  if path.isEmpty then return
  let snapshot := Json.mkObj (("phase", toJson phase) :: fields)
  let temporary := path ++ ".tmp"
  -- Progress is diagnostic and a write failure must not change the proof result.
  try
    IO.FS.writeFile temporary snapshot.compress
    IO.FS.rename temporary path
  catch _ => pure ()

/-- Run `cmd` with its proofs elaborated at once. On an error nothing it did is
kept, and the error's text is returned. -/
private def tryCommand (cmd : Syntax) : CommandElabM (Option String) := do
  let saved ← get
  modify fun s => { s with messages := {} }
  let failure ← try
      withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand cmd)
      let errors := (← get).messages.toList.filter (·.severity == .error)
      if errors.isEmpty then
        pure none
      else
        -- The text alone: a `file:line:col: error:` prefix in a report would read as an error of the run.
        let texts ← errors.mapM fun m => do
          let text ← m.data.toString
          pure s!"line {m.pos.line}: {text}"
        pure (some ("\n".intercalate texts))
    catch ex => pure (some (← ex.toMessageData.toString))
  match failure with
  | some text => set saved; return some text
  | none =>
    modify fun s => { s with messages := saved.messages ++ s.messages }
    return none

private def parseCommand (text : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => pure stx
  | .error e => throwError "generated command does not parse: {e}\n{text}"

/-- The model's sorts and their instances as binders, the sorts implicit. -/
private def sortBinders (ctx : Ctx) : CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :=
  ctx.cBinders.mapM fun b => match b with
    | `(bracketedBinder| ($x:ident : $t)) => `(bracketedBinder| {$x : $t})
    | _ => pure ⟨b⟩

/-- Run `k` with the model's sorts and their instances in the local context. -/
private def withSorts (ctx : Ctx) (k : Array Expr → TermElabM α) : CommandElabM α := do
  let binders ← sortBinders ctx
  liftTermElabM <| Term.elabBinders binders k

/-- `#rg_source "file" "text"`: the declarations of an agent's source file, one command at a time.
A command that fails (it does not parse or does not elaborate) is left out, and
reported with its line in the file: only what cites it is affected. -/
syntax (name := rgSource) "#rg_source " str str : command
@[command_elab rgSource] def elabRgSource : CommandElab := fun stx => do
  let some file := stx[1].isStrLit? | throwUnsupportedSyntax
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  let input := Parser.mkInputContext text file
  let mut state : Parser.ModuleParserState := {}
  let mut failed : Array Json := #[]
  let mut declared := 0
  repeat
    let scope ← getScope
    let (cmd, next, parsed) := Parser.parseCommand input
      { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls } state {}
    state := next
    if Parser.isTerminalCommand cmd then break
    let line := (input.fileMap.toPosition (cmd.getPos?.getD 0)).line
    if parsed.hasErrors then
      let texts ← parsed.toList.mapM (·.data.toString)
      failed := failed.push (Json.mkObj [("line", toJson line), ("error", toJson ("\n".intercalate texts))])
      continue
    -- An elaboration error (a proof that fails becomes `sorry` with an error) leaves nothing.
    let outcome ← withReader (fun ctx => { ctx with fileName := file, fileMap := input.fileMap }) do
      tryCommand cmd
    match outcome with
    | some error =>
      failed := failed.push (Json.mkObj [("line", toJson line), ("error", toJson error)])
    | none => declared := declared + 1
  report "rg_source" [("file", toJson file), ("commands", toJson declared), ("failed", Json.arr failed)]

/-- The SMT axioms each action's composed theorem depends on, as its audit found them (`#rg_action`);
emptied where a split begins (`#rg_begin`), so that no entry of another elaboration is read. -/
private initialize actionAxioms : IO.Ref (NameMap (Array Name)) ← IO.mkRef {}

syntax (name := rgBegin) "#rg_begin " ident " [" ident,* "]" " [" ident,* "]" : command
@[command_elab rgBegin] def elabRgBegin : CommandElab := fun stx => do
  saveProgress (inveil.rg.progressFile.get (← getOptions)) "preparing_component_obligations"
  let ctx ← selfCtx stx[1].getId
  -- The sorts and the actions the driver read in the model's text are the model's.
  let sorts := ctx.cSorts.map (·.getId)
  unless stx[3].getSepArgs.map (·.getId) == sorts do
    throwError "the sorts of {ctx.C.name} are {sorts}"
  let acts := (ctx.C.procedures.filter fun p => p.info matches .action _ _).map (·.name)
  let owned := stx[6].getSepArgs.map (·.getId)
  let unowned := acts.filter (!owned.contains ·)
  let unknown := owned.filter (!acts.contains ·)
  unless unowned.isEmpty && unknown.isEmpty && owned.size == acts.size do
    throwError "every action of {ctx.C.name} has exactly one owner: not owned {unowned}, not actions {unknown}"
  actionAxioms.set {}
  let binders ← sortBinders ctx
  elabCommand (← `(command| variable $binders*))

/-- The names of the model's immutable and mutable fields, in the order of its structures. -/
private def fieldNames (mod : Veil.Module) : Array Name × Array Name :=
  (mod.immutableComponents.map (·.name), mod.mutableComponents.map (·.name))

syntax (name := rgView) "#rg_view " ident ident &" of " ident " [" ident,* "]" : command
@[command_elab rgView] def elabRgView : CommandElab := fun stx => do
  let ctx ← selfCtx stx[4].getId
  let fields := stx[6].getSepArgs.map (·.getId)
  let known := (fieldNames ctx.C).2
  for f in fields do
    unless known.contains f do throwError "{f} is not a mutable field of {ctx.C.name}"
  let stT := ctx.cStateT
  let types ← withSorts ctx fun _ => fields.mapM fun f => do
    let state ← elabType stT
    withLocalDeclD `s state fun s => do
      let ty ← whnf (← inferType (← mkProjection s f))
      return (← ppExpr ty).pretty 100000
  let sorts := " ".intercalate (ctx.cSorts.map (·.getId.toString)).toList
  let v := stx[1].getId
  let body := "\n".intercalate ((fields.zip types).map fun (f, t) => s!"  {f} : {t}").toList
  elabCommand (← parseCommand s!"structure {v} ({sorts} : Type) where\n{body}")
  let entries := ", ".intercalate (fields.map fun f => s!"{f} := s.{f}").toList
  let view : Ident := ⟨stx[2]⟩
  let vT ← `($(mkIdent v) $(ctx.cSorts)*)
  let literal ← match Parser.runParserCategory (← getEnv) `term ("fun s => { " ++ entries ++ " }") with
    | .ok t => pure (⟨t⟩ : Term)
    | .error e => throwError "view does not parse: {e}"
  elabCommand (← `(command| @[reducible] def $view : $stT → $vT := $literal))

/-- `core` (a model's `Invariants.core_simplified` or `Assumptions.core_simplified`)
applied to the fields of `th`, then to those of `x` that `x`'s structure has
and to fresh variables for the others; with the fresh variables. -/
private partial def applyFields (core : Expr) (names : List Name) (owner : Name → Option Expr)
    (k : Expr → Array Expr → TermElabM α) (fresh : Array Expr := #[]) : TermElabM α := do
  match names with
  | [] => k core fresh
  | f :: rest =>
    match owner f with
    | some x => applyFields (mkApp core (← mkProjection x f)) rest owner k fresh
    | none =>
      let .forallE _ domain _ _ ← whnf (← inferType core) | throwError "{core} takes no field {f}"
      withLocalDeclD f domain fun v => applyFields (mkApp core v) rest owner k (fresh.push v)

private def coreTerm (ctx : Ctx) (which : Name) (theoryOnly := false) : CommandElabM Term := do
  let sorts := ctx.cSorts
  let disp ← `(@$(mkIdent (ctx.C.name ++ fieldAbstractDispatcherName)) $sorts*)
  let named := fun (x : Ident) (v : Term) => `(Lean.Parser.Term.namedArgument| ($x:ident := $v))
  -- Every explicit parameter by name: one left out would become a binder of the term.
  let mut args := #[← named (mkIdent environmentTheoryName) ctx.cTheoryT]
  unless theoryOnly do
    -- The representation of the plain function fields, by name: no instance search finds it
    -- outside the model's namespace.
    let rep ← `($(mkIdent (ctx.C.name ++ instAbstractFieldRepresentationName)) $sorts*)
    let lawful ← `($(mkIdent (ctx.C.name ++ instLawfulAbstractFieldRepresentationName)) $sorts*)
    args := args.push (← named (mkIdent environmentStateName) ctx.cStateT)
    args := args.push (← named (mkIdent fieldConcreteTypeName) disp)
    args := args.push (← named (mkIdent fieldRepresentationName) rep)
    args := args.push (← named (mkIdent lawfulFieldRepresentationName) lawful)
  for s in sorts do
    args := args.push (← named s s)
  let core := mkIdent (ctx.C.name ++ which ++ `core_simplified)
  return ⟨mkNode ``Lean.Parser.Term.app #[core, mkNullNode (args.map (·.raw))]⟩

/-- Declare `name vars… th x? : Prop := body`, reducible. -/
private def declarePredicate (name : Name) (vars binders : Array Expr) (body : Expr) : TermElabM Unit := do
  let xs := vars ++ binders
  let value ← instantiateMVars (← mkLambdaFVars xs body)
  let ty ← instantiateMVars (← mkForallFVars xs (mkSort .zero))
  if value.hasMVar || ty.hasMVar then throwError "{name}: its statement has unassigned parts"
  addDecl <| .defnDecl <| mkDefinitionValEx name [] ty value .abbrev .safe [name]
  setReducibleAttribute name

/-- The clauses the model's `Invariants` is the conjunction of, in its order: what `hinv` of a
goal comes from (`#rg_vc`). -/
private def invariantClauses (ctx : Ctx) : CommandElabM (Array Name) := liftTermElabM do
  let info ← getConstInfo (ctx.C.name ++ assembledInvariantsName)
  let some value := info.value? | throwError "{ctx.C.name} has no invariant"
  lambdaTelescope value fun _ body => do
    let mut rest := body
    let mut names := #[]
    repeat
      match rest.and? with
      | some (head, tail) =>
        let .const n _ := head.getAppFn | throwError "a conjunct of the invariant is not a clause: {head}"
        names := names.push n
        rest := tail
      | none => break
    let .const n _ := rest.getAppFn | throwError "a conjunct of the invariant is not a clause: {rest}"
    return (names.push n).map (·.replacePrefix ctx.C.name .anonymous)

/-- A structure literal of the model's theory (`State` for the state) whose field `f` is `field f`. -/
private def literal (struct : Name) (ty : Expr) (field : Name → MetaM Expr) : MetaM Expr := do
  let some info := getStructureInfo? (← getEnv) struct | throwError "{struct} is not a structure"
  let .const _ levels := ty.getAppFn | throwError "{ty} is not a structure type"
  let ctor := (getStructureCtor (← getEnv) struct).name
  mkAppN (mkAppN (.const ctor levels) ty.getAppArgs) <$> info.fieldNames.mapM field

syntax (name := rgClauses) "#rg_clauses " ident &" of " ident &" on " ident " [" ident,* "]" (&" all")? : command
@[command_elab rgClauses] def elabRgClauses : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let all ← invariantClauses ctx
  -- `all`: every clause of the invariant, in its order (what `hinv` is in a goal).
  let chosen := if stx[9].isNone then stx[7].getSepArgs.map (·.getId) else all
  for c in chosen do
    unless all.contains c do throwError "{c} is not a clause of {ctx.C.name}"
  let whole := stx[5].getId == `State
  let viewId : Ident := ⟨stx[5]⟩
  let vT ← if whole then pure ctx.cStateT else `($viewId $(ctx.cSorts)*)
  let name := (← getCurrNamespace) ++ stx[1].getId
  let rep := mkIdent (ctx.C.name ++ instAbstractFieldRepresentationName)
  let unfold : Array Ident := #[mkIdent ``IsSubReaderOf.readFrom, mkIdent ``IsSubStateOf.getFrom,
    mkIdent ``Veil.FieldRepresentation.get, rep, mkIdent ``id]
  -- Each clause as a function of the theory and the whole state, then on the view.
  let thId := mkIdent `rgTh
  let stId := mkIdent `rgSt
  let mut apps : Array Term := #[]
  for c in chosen do
    apps := apps.push (← clauseApp ctx.C (ctx.cSorts.map (⟨·⟩)) c ctx.cTheoryT ctx.cStateT thId stId)
  let stateName := ctx.C.name ++ `State
  let theoryName := ctx.C.name ++ `Theory
  withSorts ctx fun vars => do
    let thT ← elabType ctx.cTheoryT
    let stT ← elabType ctx.cStateT
    let xT ← elabType vT
    let seen ← if whole then pure (getStructureFields (← getEnv) stateName) else do
      let .const struct _ := (← whnf xT).getAppFn | throwError "{xT} is not a structure"
      pure (getStructureFields (← getEnv) struct)
    withLocalDeclD `th thT fun th => withLocalDeclD `x xT fun x => do
      -- The theory and the state as literals: a clause unfolds on them by reduction alone.
      let thLit ← literal theoryName thT fun f => mkProjection th f
      let mut fresh : Array Expr := #[]
      let mut fields : Array Expr := #[]
      let stateFields := getStructureFields (← getEnv) stateName
      let .const _ levels := stT.getAppFn | throwError "{stT} is not a structure type"
      let ctorType ← instantiateForall (← inferType (.const (getStructureCtor (← getEnv) stateName).name levels))
        stT.getAppArgs
      let mut ctorType := ctorType
      for f in stateFields do
        let .forallE _ domain body _ := ctorType | throwError "unexpected constructor of {stateName}"
        let value ← if seen.contains f then mkProjection x f else do
          let v ← mkFreshExprMVar domain (userName := f)
          fresh := fresh.push v
          pure v
        fields := fields.push value
        ctorType := body.instantiate1 value
      let stLit := mkAppN (mkAppN (.const (getStructureCtor (← getEnv) stateName).name levels) stT.getAppArgs) fields
      let mut parts : Array Expr := #[]
      for (c, app) in chosen.zip apps do
        let fn ← elabTerm (← `(fun ($thId : $(ctx.cTheoryT)) ($stId : $(ctx.cStateT)) => $app)) none
        synthesizeSyntheticMVarsNoPostponing
        let applied := (mkApp2 (← instantiateMVars fn) thLit stLit).headBeta
        -- Unfold the clause and its representation, as a tactic would on a hypothesis.
        let goal ← mkFreshExprMVar (← mkArrow applied (mkConst ``True))
        let h := mkIdent `rgClause
        let tactic ← `(tactic| (
          intro $h:ident
          unfold $(mkIdent (ctx.C.name ++ c)):ident at $h:ident
          try dsimp only [$[$unfold:ident],*] at $h:ident))
        let [g] ← Tactic.run goal.mvarId! (Tactic.evalTactic tactic) | throwError "cannot unfold clause {c}"
        let part ← g.withContext do
          let some decl := (← getLCtx).findFromUserName? `rgClause | throwError "cannot unfold clause {c}"
          instantiateMVars decl.type
        for v in fresh do
          if (part.find? fun e => e == v).isSome then
            throwError "clause {c} mentions the field {(← v.mvarId!.getDecl).userName}, which {stx[5].getId} does not have"
        parts := parts.push part
      let conjunction := match parts.toList.reverse with
        | [] => mkConst ``True
        | last :: before => before.foldl (fun acc p => mkAnd p acc) last
      declarePredicate name vars #[th, x] conjunction

syntax (name := rgAssumptions) "#rg_assumptions " ident &" of " ident : command
@[command_elab rgAssumptions] def elabRgAssumptions : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let (fixed, _) := fieldNames ctx.C
  let name := (← getCurrNamespace) ++ stx[1].getId
  if !(← getEnv).contains (ctx.C.name ++ assembledAssumptionsName ++ `core_simplified) then
    -- A model without assumptions.
    withSorts ctx fun vars => do
      withLocalDeclD `th (← elabType ctx.cTheoryT) fun th => declarePredicate name vars #[th] (mkConst ``True)
    return
  let core ← coreTerm ctx assembledAssumptionsName (theoryOnly := true)
  withSorts ctx fun vars => do
    let thT ← elabType ctx.cTheoryT
    let core ← elabTerm core none
    synthesizeSyntheticMVarsNoPostponing
    let core ← instantiateMVars core
    withLocalDeclD `th thT fun th =>
      applyFields core fixed.toList (fun _ => some th) fun applied _ => do
        let some body ← unfoldDefinition? applied | throwError "cannot unfold the model's assumptions"
        declarePredicate name vars #[th] body.headBeta

section WpLaws

open Loom.Order PartialCorrectness DemonicChoice

/-- The WP reads the same theory before and after the action. Freeze the postcondition's
theory argument so monotonicity only needs an implication at the current theory. -/
private theorem wpFreezeTheory {handler : Int → Prop} [IsHandler handler]
    (act : VeilM m ρ σ Unit) (p : RProp Unit ρ σ) (th : ρ) :
    wp act (fun u _ t => p u th t) th = wp act p th := by
  induction act with
  | pure u => rfl
  | vis c f ih => simp only [NonDetT.wp_vis, ReaderT.wp_eq, ih]
  | pickCont τ guard f ih => simp only [NonDetT.wp_pickCont, pi_iInf_apply, pi_himp_apply, ih]

private theorem localWpMono {act : VeilM .external ρ σ Unit} {handler : Int → Prop}
    {th : ρ} {st : σ} (pred : RProp Unit ρ σ → Prop)
    (bridge : ∀ post, [IgnoreEx handler| wp act post th st] = pred post)
    (p q : RProp Unit ρ σ) (h : ∀ u t, p u th t → q u th t) : pred p → pred q := by
  rw [← bridge p, ← bridge q]
  letI : IsHandler handler := ⟨⟩
  have step := wp_cons act (fun u _ t => p u th t) (fun u _ t => q u th t) (fun u _ t => h u t) th st
  rw [wpFreezeTheory (handler := handler) act p, wpFreezeTheory (handler := handler) act q] at step
  exact step

private theorem localWpAnd {act : VeilM .external ρ σ Unit} {handler : Int → Prop}
    {th : ρ} {st : σ} (pred : RProp Unit ρ σ → Prop)
    (bridge : ∀ post, [IgnoreEx handler| wp act post th st] = pred post)
    (p q : RProp Unit ρ σ) : pred p → pred q → pred (fun u r t => p u r t ∧ q u r t) := by
  rw [← bridge p, ← bridge q, ← bridge]
  have eq := [IgnoreEx handler| DemonicChoice.NonDetT.wp_iInf act
    (fun b : Bool => if b then q else p)]
  have atState := congrFun (congrFun eq th) st
  simp only [iInf_bool_eq, Bool.false_eq_true, ↓reduceIte, pi_inf_apply, prop_inf] at atState
  intro hp hq
  exact atState.mpr ⟨hp, hq⟩

end WpLaws

private def predName (mod act : Name) : Name := toWpLocalPredName (toExtName (mod ++ act))

/-- Instantiate a generated WP equality at its RHS. Match the application arguments
directly so unification never needs to unfold the generated WP or action. -/
private def wpEquation (name : Name) (rhs : Expr) : MetaM (Expr × Expr) := do
  let equation ← mkConstWithFreshMVarLevels name
  let (args, _, ty) ← forallMetaTelescope (← inferType equation)
  let some (_, lhs, target) := ty.eq? | throwError "{name} is not a WP equality"
  unless target.getAppFn == rhs.getAppFn && target.getAppNumArgs == rhs.getAppNumArgs do
    throwError "unexpected right-hand side in {name}"
  for (arg, expected) in target.getAppArgs.zip rhs.getAppArgs do
    unless ← isDefEq arg expected do
      throwError "cannot match the arguments of {name}"
  for arg in args do
    unless ← arg.mvarId!.isAssigned do
      let ty ← instantiateMVars (← inferType arg)
      -- Veil can retain extra decidability arguments in the equality even
      -- though the simplified predicate has eliminated them.
      let value ← forallTelescope ty fun xs body => do
        if body.isAppOfArity ``Decidable 1 then
          mkLambdaFVars xs (mkApp (Lean.mkConst ``Classical.propDecidable) body.appArg!)
        else
          synthInstance ty
      arg.mvarId!.assign value
  return (← instantiateMVars lhs, ← instantiateMVars (mkAppN equation args))

private def declareWpLaw (act : Name) (law : Name) : TermElabM Unit := do
  let external := toExtName act
  let pred ← mkConstWithFreshMVarLevels (toWpLocalPredName external)
  let (ty, proof) ← forallTelescope (← inferType pred) fun args _ => do
    let postIndex := args.size - 3
    let post := args[postIndex]!
    let th := args[postIndex + 1]!
    let st := args[postIndex + 2]!
    let localApp := mkAppN pred args
    -- Semantic WP = precomputed WP = simplified local predicate.
    let (precomputed, localEq) ← wpEquation (toWpEqLocalName external) localApp
    let (_, wpEq) ← wpEquation (toWpEqName external) precomputed
    let localWp ← mkLambdaFVars #[post] localApp
    let bridge ← mkLambdaFVars #[post] (← mkEqTrans wpEq localEq)
    withLocalDeclD `Q (← inferType post) fun q => do
      let finish (theoremName : Name) (extra : Array Expr) := do
        let value ← mkAppM theoremName (#[localWp, bridge, post, q] ++ extra)
        let binders := args ++ #[q] ++ extra
        let goal ← Core.betaReduce (← inferType value)
        return (← mkForallFVars binders goal, ← mkLambdaFVars binders value)
      if law == `rg_mono then
        let hType ← withLocalDeclD `u (Lean.mkConst ``Unit) fun u => do
          withLocalDeclD `t (← inferType st) fun t => do
            mkForallFVars #[u, t] (← mkArrow (mkApp3 post u th t) (mkApp3 q u th t))
        withLocalDeclD `h hType fun h => finish ``localWpMono #[h]
      else
        finish ``localWpAnd #[]
  addDecl <| .thmDecl <| mkTheoremValEx (act ++ law) [] ty proof []

private def elabRgWpLaw (stx : Syntax) (law : Name) : CommandElabM Unit := do
  let act := stx[1].getId
  let mod := stx[3].getId
  let kind := law.toString
  let fields := [("action", toJson act.toString)]
  unless (← getEnv).contains (predName mod act) do
    report kind (fields ++ [("status", Json.str "missing"),
      ("detail", Json.str "Veil generated no local weakest precondition for this action")])
    return
  try
    liftTermElabM (declareWpLaw (mod ++ act) law)
    report kind (fields ++ [("status", Json.str "proved")])
  catch ex =>
    report kind (fields ++ [("status", Json.str "error"), ("detail", toJson (← ex.toMessageData.toString))])

syntax (name := rgMono) "#rg_mono " ident &" of " ident : command
@[command_elab rgMono] def elabRgMono : CommandElab := fun stx => elabRgWpLaw stx `rg_mono

syntax (name := rgAnd) "#rg_and " ident &" of " ident : command
@[command_elab rgAnd] def elabRgAnd : CommandElab := fun stx => elabRgWpLaw stx `rg_and

/-- `name : ty`, proved by the declaration `proof`. -/
private def kernelLemma (name : Ident) (ty : Term) (proof : Ident) : CommandElabM Unit := do
  let failure ← tryCommand (← `(command| theorem $name : $ty := $proof))
  report "rg_lemma" [("lemma", toJson name.getId.toString), ("engine", "kernel"),
    ("status", if failure.isNone then "proved" else "error"), ("detail", toJson (failure.getD ""))]

/-- How a solver-proved obligation is attempted: the run's way (its finite-model-find settings and
limits), or a recorded configuration replayed exactly: one finite-model-find setting and the
attempts' (resource limit, time limit), in order. -/
private structure Attempts where
  replay : Option (Bool × Array (Nat × Nat)) := none

/-- `replay on|off R T R' T'…`, as the driver writes a recorded configuration. -/
syntax rgReplay := &" replay " ident num*

private def attemptsOf (stx : Syntax) : CommandElabM Attempts := do
  if stx.isNone then return {}
  let fmf ← match stx[0][1].getId with
    | `on => pure true | `off => pure false | other => throwError "replay: on or off, not {other}"
  let nums := stx[0][2].getArgs.map (·.isNatLit?.getD 0)
  if nums.isEmpty || nums.size % 2 != 0 then throwError "replay: pairs of a resource limit and a time limit"
  let limits := (List.range (nums.size / 2)).toArray.map fun i => (nums[2 * i]!, nums[2 * i + 1]!)
  return { replay := some (fmf, limits) }

/-- A solver-proved obligation the file has stated and `#rg_solve` has not yet run. -/
private structure SmtJob where
  ctx : Ctx
  name : Ident
  unfold : Array Ident
  ty : Term
  how : Attempts

/-- What the attempts at an obligation gave: each attempt, the configuration that decided it
(finite model finding, resource limit, time limit), a counterexample. -/
private structure SmtAnswer where
  tried : Array Json := #[]
  decided : Option (Bool × Nat × Nat) := none
  counterexample : Json := Json.null

private initialize smtJobs : IO.Ref (Array SmtJob) ← IO.mkRef #[]

/-- `name : ty` as an axiom, if the solver proves `ty` with `unfold` unfolded: stated here, attempted
by `#rg_solve`. -/
private def smtLemma (ctx : Ctx) (name : Ident) (unfold : Array Ident) (ty : Term) (how : Attempts := {}) :
    CommandElabM Unit :=
  smtJobs.modify (·.push { ctx, name, unfold, ty, how })

/-- The attempts at `job`, in order, until one decides it. It declares nothing, so that the
obligations can be attempted at once. Its fresh names come from a generator of its own (as
`harness_fresh_names` gives a goal's attempt): the query does not depend on what ran before it or
beside it. -/
private def attempt (job : SmtJob) : CommandElabM SmtAnswer := do
  let binders ← sortBinders job.ctx
  let statement ← `(∀ $binders*, $(job.ty))
  -- Unfold pre/all before veil_bmc: its veil_intros and recursive veil_destruct
  -- introduce each conjunct as a separate premise before veil_smt runs.
  let tactic ← `(Lean.Parser.Tactic.tacticSeq|
    simp only [$[$(job.unfold):ident],*, $(mkIdent ``Veil.letEq):ident, $(mkIdent ``funext_iff):ident]
    veil_bmc)
  -- Each attempt: (finite model finding, resource limit, time limit).
  let attempts : List (Bool × Nat × Nat) ← match job.how.replay with
    | some (fmf, limits) => pure (limits.toList.map fun (r, s) => (fmf, r, s))
    | none => do
      let rlimit := veil.smt.rlimit.get (← getOptions)
      let timeout := veil.smt.timeout.get (← getOptions)
      pure ((← fmfSettings).map (·, rlimit, timeout))
  let mut answer : SmtAnswer := {}
  for (fmf, rlimit, timeout) in attempts do
    liftCoreM <| setNGen { namePrefix := `_rg_attempt, idx := 1 }
    let (outcome, model, elapsed, solver) ←
      withScope (fun sc => { sc with opts := (veil.smt.finiteModelFind.set sc.opts fmf)
                                               |> (veil.smt.rlimit.set · rlimit) }) <|
        runQuery statement tactic job.name.getId timeout fun model => do
          let values ← model.ctx.runMetaM <| model.values.mapM fun (key, value) => do
            return Json.mkObj [("term", toJson (toString (← ppExpr key))),
              ("value", toJson (toString (← ppExpr value)))]
          return toJson values
    answer := { answer with tried := answer.tried.push <| Json.mkObj [
      ("fmf", if fmf then "on" else "off"), ("status", toJson outcome.status),
      ("rlimit", toJson rlimit), ("timeout", toJson timeout),
      ("elapsed_ms", toJson elapsed), ("solver_ms", toJson solver),
      ("detail", toJson (match outcome with | .unknown s | .error s => s | _ => ""))] }
    match outcome with
    | .unsat => answer := { answer with decided := some (fmf, rlimit, timeout) }; break
    | .sat _ => answer := { answer with counterexample := model.getD Json.null }; break
    | _ => pure ()
  return answer

/-- The axiom of a decided obligation, registered as an SMT VC axiom is, and the obligation's report. -/
private def conclude (job : SmtJob) (answer : SmtAnswer) : CommandElabM Unit := do
  let name := job.name
  let tried := answer.tried
  let mut status := (tried.back?.bind (·.getObjValAs? String "status" |>.toOption)).getD "error"
  let mut detail := (tried.back?.bind (·.getObjValAs? String "detail" |>.toOption)).getD ""
  if answer.decided.isSome then
    match ← tryCommand (← `(command| axiom $name : $(job.ty))) with
    | some text => status := "error"; detail := text
    | none =>
      let full := (← getCurrNamespace) ++ name.getId
      let info ← getConstInfo full
      liftCoreM <| registerSmtVCAxiom
        { name := full, veilModule := job.ctx.C.name, vc := name.getId, typeHash := (ConstantInfo.type info).hash }
      status := "proved"
  let (fmf, rlimit, timeout) := match answer.decided with
    | some (f, r, s) => ((if f then "on" else "off" : String) |> toJson, toJson r, toJson s)
    | none => (Json.null, Json.null, Json.null)
  report "rg_lemma" [("lemma", toJson name.getId.toString), ("engine", "smt"), ("status", toJson status),
    ("replayed", toJson job.how.replay.isSome),
    -- The configuration that decided it: what a later check replays.
    ("fmf", fmf), ("rlimit", rlimit), ("timeout", timeout), ("attempts", Json.arr tried),
    ("counterexample", answer.counterexample), ("detail", toJson detail)]

/-- `#rg_solve`: every solver-proved obligation stated since the last one, attempted at once (a
task each, as many at a time as Lean's task pool has threads), then concluded in the order they
were stated: an obligation's attempts, axiom and report are what they are when it runs alone. -/
syntax (name := rgSolve) "#rg_solve" : command
@[command_elab rgSolve] def elabRgSolve : CommandElab := fun _ => do
  let jobs ← smtJobs.modifyGet fun jobs => (jobs, #[])
  let path := inveil.rg.progressFile.get (← getOptions)
  let publish (completed : Nat) := saveProgress path "checking_component_obligations"
    [("completed", toJson completed), ("total", toJson jobs.size)]
  let progress ← if path.isEmpty || jobs.isEmpty then pure none else liftIO do
    let completed ← IO.mkRef (0 : Nat)
    let stop ← IO.CancelToken.new
    publish 0
    -- Answers are registered in source order, but any worker can finish first.
    let reporter ← IO.asTask (prio := .dedicated) do
      let mut previous := 0
      repeat
        if ← stop.isSet then break
        let count ← completed.get
        if count != previous then
          publish count
          previous := count
        IO.sleep 250
    pure (some (completed, stop, reporter))
  try
    let run ← wrapAsync (fun (job : SmtJob) => do
      try attempt job finally
        if let some (completed, _, _) := progress then completed.modify (· + 1)) (cancelTk? := none)
    let tasks ← jobs.mapM fun job => (run job).asTask
    for (job, task) in jobs.zip tasks do
      let answer ← match ← IO.wait task with
        | .ok answer => pure answer
        | .error ex =>
          let text ← ex.toMessageData.toString
          pure { tried := #[Json.mkObj [("status", "error"), ("detail", toJson text)]] }
      conclude job answer
  finally
    if let some (_, stop, reporter) := progress then
      stop.set
      let _ ← IO.wait reporter
  saveProgress path "composing_component_proofs"

/-- The statement of the cover lemma of action `act`: on every state where the
assumptions and the invariant hold (the assumptions alone for the initializer),
the action's weakest precondition of `post`, a term in `th`, `s` (the state
before; no part of the initializer's) and `t` (the state after). -/
private def coverStatement (ctx : Ctx) (act : Name) (post : Term) (pre : Option Ident := none) : CommandElabM Term := do
  let pred := predName ctx.C.name act
  let info ← getConstInfo pred
  let params ← liftTermElabM <| forallTelescope (ConstantInfo.type info) fun args _ => do
    let sorts ← args.filterM fun a => do
      let ty ← inferType a
      return ty.isSort || (← isClass? ty).isSome
    (args.extract sorts.size (args.size - 4)).mapM fun p => do
      return (mkIdent (← p.fvarId!.getUserName), ← PrettyPrinter.delab (← inferType p))
  let th := mkIdent `th
  let s := mkIdent `s
  let t := mkIdent `t
  let handler := mkIdent `handler
  let mut binders ← params.mapM fun (x, ty) => `(bracketedBinder| ($x : $ty))
  binders := binders.push (← `(bracketedBinder| ($handler : Int → Prop)))
  binders := binders.push (← `(bracketedBinder| ($th : $(ctx.cTheoryT))))
  binders := binders.push (← `(bracketedBinder| ($s : $(ctx.cStateT))))
  let names := params.map (·.1)
  let goal ← `($(mkIdent pred) $(ctx.cSorts)* $names* $handler (fun _ _ $t => $post) $th $s)
  let assumed := mkIdent `RG.assumptions
  if act == `initializer then `(∀ $binders*, $assumed $th → $goal)
  else `(∀ $binders*, $assumed $th → $(pre.getD (mkIdent `RG.all)) $th $s → $goal)

syntax (name := rgLemma) "#rg_lemma " ident " : " term " := " ident : command
@[command_elab rgLemma] def elabRgLemma : CommandElab := fun stx =>
  kernelLemma ⟨stx[1]⟩ ⟨stx[3]⟩ ⟨stx[5]⟩

syntax (name := rgSmtLemma) "#rg_smt_lemma " ident &" of " ident " [" ident,* "]" (rgReplay)? " : " term : command
@[command_elab rgSmtLemma] def elabRgSmtLemma : CommandElab := fun stx => do
  smtLemma (← selfCtx stx[3].getId) ⟨stx[1]⟩ (stx[5].getSepArgs.map (⟨·⟩)) ⟨stx[9]⟩ (← attemptsOf stx[7])

syntax (name := rgCover) "#rg_cover " ident &" of " ident &" for " ident " : " term " := " ident : command
@[command_elab rgCover] def elabRgCover : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  kernelLemma ⟨stx[1]⟩ (← coverStatement ctx stx[5].getId ⟨stx[7]⟩) ⟨stx[9]⟩

syntax (name := rgSmtCover) "#rg_smt_cover " ident &" of " ident &" for " ident " [" ident,* "]" (rgReplay)? " : " term : command
@[command_elab rgSmtCover] def elabRgSmtCover : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let unfold : Array Ident := stx[7].getSepArgs.map (⟨·⟩)
  let unfold := unfold ++ #[mkIdent (predName ctx.C.name stx[5].getId), mkIdent `RG.assumptions, mkIdent `RG.all]
  smtLemma ctx ⟨stx[1]⟩ unfold (← coverStatement ctx stx[5].getId ⟨stx[11]⟩) (← attemptsOf stx[9])

/-- An owned action preserves its owner's invariant, or satisfies its guarantee and
all observer frames, assuming only that owner's invariant and imports. -/
syntax (name := rgStep) "#rg_step " ident &" of " ident &" for " ident
  &" given " ident " : " term " := " ident : command
@[command_elab rgStep] def elabRgStep : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  kernelLemma ⟨stx[1]⟩ (← coverStatement ctx stx[5].getId ⟨stx[9]⟩ (some ⟨stx[7]⟩)) ⟨stx[11]⟩

syntax (name := rgSmtStep) "#rg_smt_step " ident &" of " ident &" for " ident
  &" given " ident " [" ident,* "]" (rgReplay)? " : " term : command
@[command_elab rgSmtStep] def elabRgSmtStep : CommandElab := fun stx => do
  let ctx ← selfCtx stx[3].getId
  let unfold : Array Ident := stx[9].getSepArgs.map (⟨·⟩)
  let unfold := unfold ++ #[mkIdent (predName ctx.C.name stx[5].getId), mkIdent `RG.assumptions, ⟨stx[7]⟩]
  smtLemma ctx ⟨stx[1]⟩ unfold (← coverStatement ctx stx[5].getId ⟨stx[13]⟩ (some ⟨stx[7]⟩))
    (← attemptsOf stx[11])

/-- What a composed proof of a goal of action `act` uses: the theory and the state as literals of the
fields `veil_apply_local_wp` introduces, the clause hypotheses it recovers, the action's parameters,
the cover lemma applied, and the tactic that recovers the hypotheses from `hinv`. -/
private structure VCParts where
  th : Term
  st : Term
  params : Array Ident
  holes : Array Term
  handler : Term
  covered : Term
  split : TSyntax `tactic
  mono : Name

private def vcParts (ctx : Ctx) (act : Ident) (coverId : Ident)
    (pre : Option Term := none) (others : Array Ident := #[]) : CommandElabM VCParts := do
  let mono := ctx.C.name ++ act.getId ++ `rg_mono
  let (fixed, fields) := fieldNames ctx.C
  let literal := fun (pfx : Name) (fields : Array Name) =>
    `(⟨$[$(fields.map fun f => mkIdent (pfx ++ f))],*⟩)
  let th ← literal `th fixed
  let st ← literal `st fields
  let all ← invariantClauses ctx
  let hyps := all.map fun c => mkIdent (Name.mkSimple s!"rgh_{c}")
  let isInit := act.getId == `initializer
  -- The action's parameters, as `veil_apply_local_wp` introduces them.
  let predInfo ← getConstInfo (predName ctx.C.name act.getId)
  let params ← liftTermElabM <| forallTelescope (ConstantInfo.type predInfo) fun args _ => do
    let names ← args.mapM fun a => a.fvarId!.getUserName
    -- The sorts and their instances first; the handler, the postcondition, the theory and the state last.
    let sorts ← args.filterM fun a => do
      let ty ← inferType a
      return ty.isSort || (← isClass? ty).isSome
    return (names.extract sorts.size (names.size - 4)).map mkIdent
  let holes ← ctx.cSorts.mapM fun _ => `(_)
  let handler ← `(fun _ => True)
  -- The names the body and Veil's tactic use, as written.
  let has := mkIdent `has
  let hinv := mkIdent `hinv
  let given ← match pre with
    | some pre => pure pre
    | none => `(⟨$[$hyps],*⟩)
  let applyCover (id : Ident) : CommandElabM Term :=
    if isInit then `($id $handler $th $st $has)
    else `($id $params* $handler $th $st $has $given)
  -- Join just the postconditions this VC consumes, in the order of its projections.
  let covers := #[coverId] ++ others
  let mut covered ← applyCover covers.back!
  for id in covers.pop.reverse do
    let first ← applyCover id
    covered ← `($(mkIdent (ctx.C.name ++ act.getId ++ `rg_and)) $holes* $params* $handler _ $th $st _ $first $covered)
  -- `hinv` is Veil's simplified form of the invariant, in which a clause may be split or gone. Its
  -- equation gives back the invariant itself: the conjunction of the clauses, one by one.
  let sorts := ctx.cSorts
  let disp ← `(@$(mkIdent (ctx.C.name ++ fieldAbstractDispatcherName)) $sorts*)
  let rep ← `($(mkIdent (ctx.C.name ++ instAbstractFieldRepresentationName)) $sorts*)
  let lawful ← `($(mkIdent (ctx.C.name ++ instLawfulAbstractFieldRepresentationName)) $sorts*)
  let pub := mkIdent `rgPublic
  let equation := mkIdent `rgEquation
  let eqName := ctx.C.name ++ assembledInvariantsName ++ `core_simplified_eq
  -- Its instance parameters are implicit, not instance-implicit: give each by name.
  let classes ← liftTermElabM <| forallTelescope (← getConstInfo eqName).type fun args _ => do
    args.filterMapM fun a => do
      let decl ← a.fvarId!.getDecl
      if decl.binderInfo.isImplicit && (← isClass? decl.type).isSome then return some decl.userName
      return none
  let mut named : Array (TSyntax ``Lean.Parser.Term.namedArgument) := #[
    ← `(Lean.Parser.Term.namedArgument| (ρ := $(ctx.cTheoryT))),
    ← `(Lean.Parser.Term.namedArgument| (σ := $(ctx.cStateT))),
    ← `(Lean.Parser.Term.namedArgument| (χ := $disp)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep := $rep)),
    ← `(Lean.Parser.Term.namedArgument| (χ_rep_lawful := $lawful))]
  for n in classes do
    unless [`χ_rep, `χ_rep_lawful].contains n do
      named := named.push (← `(Lean.Parser.Term.namedArgument| ($(mkIdent n) := inferInstance)))
  let eqApp : Term := ⟨mkNode ``Lean.Parser.Term.app #[mkIdent eqName, mkNullNode (named.map (·.raw) ++ #[th.raw, st.raw])]⟩
  let recover ← `(tactic| (
    have $equation:ident := $eqApp
    have $pub:ident := Eq.mpr $equation:ident (by exact $hinv)
    clear $equation:ident))
  let split ← if isInit then `(tactic| skip)
    else if hyps.size == 1 then `(tactic| ($recover:tactic; have $(hyps[0]!) := $pub))
    else `(tactic| ($recover:tactic; obtain ⟨$[$hyps],*⟩ := $pub))
  return { th, st, params, holes, handler, covered, split, mono }

/-- `body` with its placeholders, the theory and the state before the step, as `parts` writes them. -/
private def placed (parts : VCParts) (body : Term) : CommandElabM Term := do
  return ⟨← body.raw.replaceM fun s => pure <|
    if s.isIdent && s.getId == `rgTh then some parts.th.raw
    else if s.isIdent && s.getId == `rgS then some parts.st.raw else none⟩

/-- The composed proof of a goal whose postcondition is `post` (a term in `th` and `t`), from `body`. -/
private def composedProof (parts : VCParts) (post : Term → Term → CommandElabM Term) (body : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) := do
  let rgT := mkIdent `rgT
  let rgCover := mkIdent `rgCover
  let q ← post parts.th rgT
  `(Lean.Parser.Tactic.tacticSeq|
    veil_apply_local_wp
    $(parts.split):tactic
    exact $(mkIdent parts.mono) $(parts.holes)* $(parts.params)* $(parts.handler) _ $(parts.th) $(parts.st)
      (fun _ _ $rgT => $q) (fun _ $rgT $rgCover => $(← placed parts body)) $(parts.covered))

/-- Declare `name params : statement := by proof` once (no proof is elaborated twice): checked
without `@[veil]`, audited for axioms, then registered with Veil (`attribute [veil]`), which only
compares its statement with the goal's. On a failure nothing it did is kept. -/
private def declareVC (name : Ident) (vc : VCData VCMetadata)
    (proof : TSyntax ``Lean.Parser.Tactic.tacticSeq) (known : Option (Array Name) := none) :
    CommandElabM (Except String (Array Name)) := do
  let saved ← get
  if let some text ← tryCommand (← `(command|
      theorem $name $(vc.params)* : $(vc.statement) := by
        ($proof:tacticSeq))) then
    return .error s!"the composed proof does not check: {text}"
  -- `known`: the SMT axioms of the audited theorem this one is a projection of. Collecting a
  -- theorem's axioms walks everything it depends on, which costs more than elaborating the projection;
  -- the audit of the attached proofs (`#harness_audit_new`) still reads every declaration.
  let smt ← match known with
    | some smt => pure smt
    | none => do
      let (unsupported, smt) ← liftCoreM <| auditAxioms ((← getCurrNamespace) ++ name.getId)
      unless unsupported.isEmpty do
        set saved
        return .error s!"depends on unsupported axioms: {unsupported}"
      pure smt
  if let some text ← tryCommand (← `(command| attribute [veil] $name:ident)) then
    set saved
    return .error s!"Veil does not take the composed proof: {text}"
  return .ok smt

/-- The name of action `act`'s composed theorem: every clause of the split after the step. -/
private def afterName (act : Name) : Name := `RG.after ++ act

syntax rgOther := " and " ident
syntax rgPre := " given " term:max
syntax (name := rgAction) "#rg_action " ident &" of " ident &" cover " ident rgOther* (rgPre)? " [" ident,* "]"
  &" clauses " " [" ident,* "]" " := " term : command
/-- `#rg_action A of M cover C [l, …] clauses [c, …] := ⟨t, …⟩`: the theorem `RG.after.A`, that action
`A` (or the initializer) keeps every listed clause, in Veil's own form of the goal with their
conjunction as its postcondition, proved once: `veil_apply_local_wp`, the clause hypotheses, the cover
lemma and the components' terms, one per clause. `#rg_vc` then derives each clause's goal from it
without unfolding the action again. If it does not check, nothing is declared, and each `#rg_vc`
composes its own goal as before. -/
@[command_elab rgAction] def elabRgAction : CommandElab := fun stx => do
  let act : Ident := ⟨stx[1]⟩
  saveProgress (inveil.rg.progressFile.get (← getOptions)) "composing_component_proofs"
    [("action", toJson act.getId.toString)]
  let ctx ← selfCtx stx[3].getId
  let coverId : Ident := ⟨stx[5]⟩
  let others : Array Ident := stx[6].getArgs.map fun arg => ⟨arg[1]⟩
  let pre : Option Term := if stx[7].isNone then none else some ⟨stx[7][0][1]⟩
  let lemmas : Array Name := stx[9].getSepArgs.map (·.getId)
  let clauses := stx[13].getSepArgs.map (·.getId)
  let body : Term := ⟨stx[16]⟩
  let fail (reason : String) : CommandElabM Unit :=
    report "rg_action" [("action", toJson act.getId.toString), ("composed", false), ("reason", toJson reason)]
  let current ← getCurrNamespace
  let env ← getEnv
  let missing := (lemmas ++ #[coverId.getId] ++ (others.map (·.getId))).filter fun n => !(env.contains (current ++ n) || env.contains n)
  unless missing.isEmpty do return ← fail s!"not proved: {", ".intercalate (missing.map (·.toString)).toList}"
  unless env.contains (ctx.C.name ++ act.getId ++ `rg_mono) do return ← fail "no monotonicity lemma"
  if clauses.isEmpty then return ← fail "no clause"
  let parts ← vcParts ctx act coverId pre others
  let mod ← getCurrentModule (errMsg := "#rg_action runs inside the model's Veil module")
  let vcs ← clauses.mapM fun c => mod.mkInvariantGoalVC act (mkIdent c) .wp
  -- Veil's statement of the first clause's goal, its postcondition the conjunction of every clause's.
  let statement ← liftTermElabM do
    let types ← vcs.mapM fun vc => do
      let ty ← elabType (← `(∀ $(vc.params)*, $(vc.statement)))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars ty
    forallTelescope types[0]! fun args first => do
      let posts ← types.mapM fun ty => do
        let body ← instantiateForall ty args
        let some post := body.getAppArgs.back? | throwError "unexpected goal {body}"
        return post
      let fn := first.getAppFn
      let firstArgs := first.getAppArgs
      let some last := firstArgs.back? | throwError "unexpected goal {first}"
      let .forallE _ ρ (.forallE _ σ _ _) _ ← whnf (← inferType last) | throwError "unexpected postcondition {last}"
      let conj ← withLocalDeclD `th ρ fun th => withLocalDeclD `st σ fun st => do
        let parts := posts.map fun p => (mkApp2 p th st).headBeta
        let body := match parts.toList.reverse with
          | [] => mkConst ``True
          | lastPart :: before => before.foldl (fun acc p => mkAnd p acc) lastPart
        mkLambdaFVars #[th, st] body
      mkForallFVars args (mkAppN fn (firstArgs.set! (firstArgs.size - 1) conj))
  let posts : Array Ident := clauses.map fun c => mkIdent (`RG.clause ++ c)
  let post := fun (th rgT : Term) => do
    let applied ← posts.mapM fun p => `($p $th $rgT)
    let mut acc := applied.back!
    for p in (applied.pop).reverse do
      acc ← `($p ∧ $acc)
    return acc
  let proof ← composedProof parts post body
  let name := current ++ afterName act.getId
  let saved ← get
  let outcome ← try
      liftTermElabM do
        let goal ← mkFreshExprSyntheticOpaqueMVar statement
        let rest ← withoutErrToSorry <| Tactic.run goal.mvarId! (Tactic.evalTactic (← `(tactic| ($proof:tacticSeq))))
        unless rest.isEmpty do throwError "unsolved goals"
        let value ← instantiateMVars goal
        if value.hasSorry || value.hasMVar then throwError "the proof is incomplete"
        addDecl <| .thmDecl <| mkTheoremValEx name [] statement value []
      let (unsupported, smt) ← liftCoreM <| auditAxioms name
      if unsupported.isEmpty then
        actionAxioms.modify (·.insert name smt)
        pure none
      else pure (some s!"depends on unsupported axioms: {unsupported}")
    catch ex => pure (some (← ex.toMessageData.toString))
  if let some reason := outcome then
    set saved
    return ← fail reason
  report "rg_action" [("action", toJson act.getId.toString), ("composed", true),
    ("clauses", toJson (clauses.map (·.toString)))]

syntax (name := rgVC) "#rg_vc " ident ident &" of " ident &" post " ident &" cover " ident
  rgOther* (rgPre)? " [" ident,* "]" " := " term : command
@[command_elab rgVC] def elabRgVC : CommandElab := fun stx => do
  let act : Ident := ⟨stx[1]⟩
  let clause : Ident := ⟨stx[2]⟩
  let ctx ← selfCtx stx[4].getId
  let postId : Ident := ⟨stx[6]⟩
  let coverId : Ident := ⟨stx[8]⟩
  let others : Array Ident := stx[9].getArgs.map fun arg => ⟨arg[1]⟩
  let pre : Option Term := if stx[10].isNone then none else some ⟨stx[10][0][1]⟩
  let lemmas := stx[12].getSepArgs.map (·.getId)
  let body : Term := ⟨stx[15]⟩
  let fail (reason : String) : CommandElabM Unit :=
    report "rg_vc" [("action", toJson act.getId.toString), ("clause", toJson clause.getId.toString),
      ("composed", false), ("reason", toJson reason)]
  let current ← getCurrNamespace
  let env ← getEnv
  let mod ← getCurrentModule (errMsg := "#rg_vc runs inside the model's Veil module")
  let vc ← mod.mkInvariantGoalVC act clause .wp
  if env.contains (current ++ vc.name) then
    return ← fail "an attached proof of this goal exists"
  let name := mkIdentFrom act vc.name
  -- `via`: from the action's composed theorem (`action`), or composed on its own (`clause`).
  let done (smt : Array Name) (via : String := "clause") : CommandElabM Unit :=
    report "rg_vc" [("action", toJson act.getId.toString), ("clause", toJson clause.getId.toString),
      ("composed", true), ("via", toJson via), ("smt_axioms", toJson (smt.map (·.toString)))]
  -- The action's composed theorem, when `#rg_action` proved it: this clause's goal follows from it by
  -- weakening the postcondition, without unfolding the action again.
  let after := current ++ afterName act.getId
  if env.contains after && (← actionAxioms.get).contains after then
    -- The clause's place in the theorem's postcondition, the conjunction of the action's clauses.
    let place ← liftTermElabM <| forallTelescope (← getConstInfo after).type fun _ goal => do
      let some post := goal.getAppArgs.back? | return none
      lambdaTelescope post fun _ conj => do
        let mut rest := conj
        let mut heads : Array Name := #[]
        repeat
          match rest.and? with
          | some (head, tail) => heads := heads.push (head.getAppFn.constName?.getD .anonymous); rest := tail
          | none => break
        heads := heads.push (rest.getAppFn.constName?.getD .anonymous)
        return (heads.idxOf? (ctx.C.name ++ clause.getId)).map fun i => (i, heads.size)
    if let some (index, count) := place then
      let rgAll := mkIdent `rgAll
      let mut picked : Term := rgAll
      for _ in [0:index] do
        picked ← `($picked.2)
      if index + 1 < count then picked ← `($picked.1)
      -- The theorem first: it fixes the postcondition the projection reads.
      -- The goal's own parameters, in order: the theorem has the same ones.
      let mut args : Array Term := #[]
      for b in vc.params do
        if b.raw.isOfKind ``Lean.Parser.Term.instBinder then
          let named := b.raw[1]
          args := args.push (← if named.isNone then `(inferInstance) else pure ⟨named[0]⟩)
        else
          args := args ++ b.raw[1].getArgs.map (⟨·⟩)
      let derived ← `(Lean.Parser.Tactic.tacticSeq|
        intros
        refine Veil.triple_weaken_postcondition _ _ _ _ (by apply @$(mkIdent after) $args*) ?_
        exact fun _ _ $rgAll => $picked)
      match ← declareVC name vc derived ((← actionAxioms.get).find? after) with
      | .ok smt => return ← done smt "action"
      | .error reason => report "rg_derive" [("action", toJson act.getId.toString),
          ("clause", toJson clause.getId.toString), ("reason", toJson reason)]
  let missing := (lemmas ++ #[coverId.getId] ++ (others.map (·.getId))).filter fun n => !(env.contains (current ++ n) || env.contains n)
  unless missing.isEmpty do return ← fail s!"not proved: {", ".intercalate (missing.map (·.toString)).toList}"
  unless env.contains (ctx.C.name ++ act.getId ++ `rg_mono) do return ← fail s!"no monotonicity lemma for {act.getId}"
  let parts ← vcParts ctx act coverId pre others
  let proof ← composedProof parts (fun th rgT => `($postId $th $rgT)) body
  match ← declareVC name vc proof with
  | .ok smt => done smt
  | .error reason => fail reason

end InVeil.RelyGuarantee.Compose
