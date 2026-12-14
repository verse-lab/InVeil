import Veil
import VeilHarness
import VeilChain.Step
import VeilRefinement.Symbolic

/-!
# `#inveil_gen_theorems`: a module's VCs as theorems

Inside a Veil module, after `#gen_spec` and the hand proofs of its VCs, it declares one theorem per
(action, clause): a hand proof's, a kernel-checked one, or an SMT-checked axiom registered for the
audit (`registerSmtVCAxiom`). The refinement chain's gate compiles the head version with it, and
`#chain_certificate` proves the head's invariant from those theorems (`inveil.final_module`).
-/

namespace InVeil.GenTheorems
open Lean Elab Command Term Meta Veil
open Veil.ModelChecker.Refinement.Symbolic

section Bridges
variable {ρ σ : Type}

/-- A TR-form VC gives the WP-form VC of the same action. -/
theorem wp_of_tr {m : Veil.Mode} {α : Type} [Inhabited α] (act : VeilM m ρ σ α) (tr : Transition ρ σ)
    (heq : act.toTransitionDerived = tr) {assu : ρ → Prop} {pre post : SProp ρ σ}
    (h : tr.meetsSpecificationIfSuccessfulAssuming assu pre post) :
    act.meetsSpecificationIfSuccessfulAssuming assu pre post := by
  unfold VeilM.meetsSpecificationIfSuccessfulAssuming
  rw [← Transition.meetsSpecificationIfSuccessful_eq, VeilM.toTransitionDerived_sound, heq]
  exact h

/-- A WP-form VC gives the TR-form VC of the same action. -/
theorem tr_of_wp {m : Veil.Mode} {α : Type} [Inhabited α] (act : VeilM m ρ σ α) (tr : Transition ρ σ)
    (heq : act.toTransitionDerived = tr) {assu : ρ → Prop} {pre post : SProp ρ σ}
    (h : act.meetsSpecificationIfSuccessfulAssuming assu pre post) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre post := by
  unfold VeilM.meetsSpecificationIfSuccessfulAssuming at h
  rw [← Transition.meetsSpecificationIfSuccessful_eq, VeilM.toTransitionDerived_sound, heq] at h
  exact h

end Bridges
/-! ## `#inveil_gen_theorems` -/

/-- Inside the abstract module, after `#gen_spec` and the manual proofs of its
VCs: wait for Veil's dischargers of all induction VCs and declare, for each
(action, clause), one proved VC under `A.inveil_vc`: the primary VC if it is
proved, else a proved alternative. Record the actual declaration name for
`#chain_certificate`.

* A VC whose proof has no `sorry` is a theorem. It uses the manual `@[veil]`
  proof when present. With `set_option veil.smt.trust false` before `#gen_spec`,
  the SMT backend reconstructs its proofs.
* A VC closed by a trusted solver answer (the `unsat` of a non-interactive
  discharger, under Veil's default trust) is an axiom of that name, stated
  exactly as the VC, and registered (`registerSmtVCAxiom`) for
  `#harness_audit`.
* Any other proof with `sorry`, or one depending on `sorryAx`, is refused.

Each VC still to discharge is tried without and then with finite model finding
(`fmfPortfolio`). Unproved and refused VCs are reported; transfer through them
is then impossible, and the concrete VCs that need them stay with Veil's own
dischargers. `(json := true)` also prints a one-line JSON report.
With `(certificate := NAME)`, register the finalized model and assemble the
induction theorem in the current namespace from the checked VCs. -/
syntax (name := inveilGenTheorems) "#inveil_gen_theorems" (ppSpace symRefOpt)* : command

/-- Wait for the kernel so a rejected declaration is reported against its VC. -/
private def addCheckedVC (decl : Declaration) : CoreM Unit :=
  withOptions (Elab.async.set · false) <| addDecl decl

private def addVCTheorem (name : Name) (vc : VerificationCondition VCMetadata SmtResult)
    (witness : Expr) : CommandElabM Unit := liftTermElabM do
  let statement ← vc.toVCStatement.type
  addCheckedVC (Declaration.thmDecl (mkTheoremValEx name [] statement witness []))

private def addVCAxiom (name : Name) (vc : VerificationCondition VCMetadata SmtResult) :
    CommandElabM UInt64 := liftTermElabM do
  let statement ← instantiateMVars (← vc.toVCStatement.type)
  if statement.hasSorry || statement.hasMVar || statement.hasFVar then
    throwError "#inveil_gen_theorems: the statement of {vc.name} is not closed"
  addCheckedVC (Declaration.axiomDecl { name := name, levelParams := [], «type» := statement, isUnsafe := false })
  return statement.hash

/-- From a WP-form VC theorem `∀ xs, (a.ext …).meetsSpecificationIfSuccessfulAssuming assu pre post`,
build its TR form `∀ xs, Transition.meetsSpecificationIfSuccessfulAssuming (a.ext.tr …) assu pre post`
as the term `fun xs => tr_of_wp act tr (a.ext.derived_eq args) (vc xs)`, directly
from the VC's own subterms. The elaborator never unifies the two forms (which
can unfold a large action program); the kernel only compares identical terms. -/
def mkTrForm (vcDecl derivedEq trName : Name) : MetaM Unit := do
  let info ← getConstInfo vcDecl
  let (ty, val) ← forallTelescope info.type fun xs body => do
    let body := body.consumeMData
    let_expr VeilM.meetsSpecificationIfSuccessfulAssuming m ρ σ α act assu pre post := body
      | throwError "mkTrForm: {vcDecl} is not a WP-form VC"
    let deq ← mkConstWithLevelParams derivedEq
    let heq := mkAppN deq act.getAppArgs
    let some (_, _, tr) := (← instantiateMVars (← inferType heq)).eq?
      | throwError "mkTrForm: {derivedEq} is not an equation"
    let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) α)
    let h := mkAppN (← mkConstWithLevelParams vcDecl) xs
    let proof := mkAppN (mkConst ``tr_of_wp) #[ρ, σ, m, α, inst, act, tr, heq, assu, pre, post, h]
    let stmt := mkAppN (mkConst ``Transition.meetsSpecificationIfSuccessfulAssuming) #[ρ, σ, tr, assu, pre, post]
    return (← mkForallFVars xs stmt, ← mkLambdaFVars xs proof)
  addDecl (Declaration.thmDecl (mkTheoremValEx trName [] ty val []))

/-- The type of a theorem `@[veil]` registers for a VC: the VC's own statement,
with its first binder strict-implicit. `@[veil]` elaborates the theorem's name
against the VC statement; with an explicit first binder and no arguments, the
app elaborator looks for optional/auto parameters with
`forallTelescopeReducing`, which `whnf`s the body and unfolds a straight-line
action's whole WP (20–36 s per VC for a large initializer, and gigabytes of
memory for a reused VC beside the dischargers). A strict-implicit binder is
not instantiated without arguments, so that search never runs. `isDefEq`,
`Expr.eqv` and the kernel ignore binder annotations. -/
def veilTheoremType (vcType : Expr) : Expr :=
  match vcType with
  | .forallE n d b _ => .forallE n d b .strictImplicit
  | e => e

/-- Declare the theorem for one concrete VC (`vcType`, the VC's own statement).
For a WP-form VC, the value is `fun xs => wp_of_tr act tr (a.ext.derived_eq args) p`,
built from the VC's own subterms, where `p` proves the TR form
`Transition.meetsSpecificationIfSuccessfulAssuming tr assu pre post` by `tac`;
for a TR-form VC, `tac` proves it directly. -/
def declareVeilThm (thmName : Name) (vcType : Expr) (derivedEq? : Option Name)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TermElabM Unit := do
  let val ← forallTelescope vcType fun xs body => withoutErrToSorry do
    let body := body.consumeMData
    let prove := fun (stmt : Expr) => do
      let p ← elabTermEnsuringType (← `(by $tac)) stmt
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p
    match derivedEq? with
    | none => mkLambdaFVars xs (← prove body)
    | some deqName =>
      let_expr VeilM.meetsSpecificationIfSuccessfulAssuming m ρ σ α act assu pre post := body
        | throwError "{thmName}: expected a WP-form VC"
      let heq := mkAppN (← mkConstWithLevelParams deqName) act.getAppArgs
      let some (_, _, tr) := (← instantiateMVars (← inferType heq)).eq?
        | throwError "{deqName} is not an equation"
      let trStmt := mkAppN (mkConst ``Transition.meetsSpecificationIfSuccessfulAssuming) #[ρ, σ, tr, assu, pre, post]
      let p ← prove trStmt
      let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) α)
      mkLambdaFVars xs (mkAppN (mkConst ``wp_of_tr) #[ρ, σ, m, α, inst, act, tr, heq, assu, pre, post, p])
  if val.hasMVar || val.hasSyntheticSorry then
    throwError "{thmName}: the generated proof is incomplete"
  addDecl (Declaration.thmDecl (mkTheoremValEx thmName [] (veilTheoremType vcType) val []))

/-- One VC of a `(json := true)` report: its action, clause and why it is listed. -/
def vcEntry (act clause : Name) (reason : String) (detail : String := "") (errors : Array String := #[]) : Json :=
  Json.mkObj ([("action", toJson act.toString), ("clause", toJson clause.toString), ("reason", toJson reason)] ++
    (if detail.isEmpty then [] else [("detail", toJson detail)]) ++
    if errors.isEmpty then [] else [("errors", toJson errors)])

/-- Where `#inveil_gen_theorems` says when it starts proving (`proving`) and when
it is done (`proved`), for a caller that bounds the proving apart from the rest
of the module's compilation; unset or empty, nowhere. -/
def provingClockEnv : String := "INVEIL_GEN_THEOREMS_CLOCK"

/-- Write the proving signal; false when the write failed. A write that fails
does not fail the proof: the signal is the caller's bookkeeping, not part of
what is proved. The caller sees the signal missing after the run (no
`proved`) and then credits none of the run's time as compilation
(`inveil.lift.compile_and_prove`). -/
def markProving (state : String) : IO Bool := do
  if let some path ← IO.getEnv provingClockEnv then
    unless path.isEmpty do
      try IO.FS.writeFile path state catch _ => return false
  return true

/-- Whether proof `e` depends on `sorryAx`: it contains `sorry`, or a constant
it uses does (`collectAxiomsCached`). -/
def dependsOnSorry (cache : IO.Ref (NameMap (Array Name))) (e : Expr) : CoreM Bool := do
  if e.hasSorry then return true
  for c in e.getUsedConstants do
    if (← collectAxiomsCached cache c).contains ``sorryAx then return true
  return false

/-- How each automatic attempt at VC `vcId` that finished ended: its name, its
status (with the solver's reasons for `unknown`) and its time. -/
def attemptsOf (mgr : VCManager VCMetadata SmtResult) (vcId : VCId) : Array String := Id.run do
  let some vc := mgr.nodes[vcId]? | return #[]
  let mut out := #[]
  for d in vc.dischargers do
    if d.isInteractive then continue
    let some res := mgr._dischargerResults[(vcId, d.id.dischargerId)]? | continue
    let (status, ms) := match res with
      | .proven _ _ t => ("proven", t)
      | .disproven _ t => ("disproven", t)
      | .unknown (some (.unknown reasons)) t => (s!"unknown ({", ".intercalate reasons.toList})", t)
      | .unknown _ t => ("unknown", t)
      | .error _ t => ("error", t)
    out := out.push s!"{d.id.name} {status} after {ms / 1000}.{ms % 1000 / 100} s"
  return out

/-- The most characters of an attempt's error message a report keeps. -/
def errorTextLimit : Nat := 600

/-- What each automatic attempt at VC `vcId` that threw an error said: its name and the first
exception's message, cut to `errorTextLimit` characters. A report that says only "error" leaves the
reader unable to tell a translation failure from a solver's. -/
def attemptErrors (mgr : VCManager VCMetadata SmtResult) (vcId : VCId) : IO (Array String) := do
  let some vc := mgr.nodes[vcId]? | return #[]
  let mut out := #[]
  for d in vc.dischargers do
    if d.isInteractive then continue
    let some (.error exs _) := mgr._dischargerResults[(vcId, d.id.dischargerId)]? | continue
    let text ← match exs[0]? with
      | some (ex, _) => ex.toMessageData.toString
      | none => pure "(no message)"
    let cut := if text.length > errorTextLimit then String.ofList (text.toList.take errorTextLimit) ++ " …" else text
    out := out.push s!"{d.id.name}: {cut}"
  return out

@[command_elab inveilGenTheorems]
def elabInveilGenTheorems : CommandElab := fun stx => do
  let mut json := false
  let mut certificate : Option Ident := none
  for (o, k, v) in optEntries ``symRefOpt stx[1] do
    match k with
    | "json" => json := isTrueOpt v
    | "certificate" =>
      if certificate.isSome then throwErrorAt o "duplicate certificate option"
      unless v.isIdent && v.getId.isAtomic do
        throwErrorAt v "expected a theorem name in the current namespace"
      certificate := some ⟨v⟩
    | _ => throwErrorAt o "unknown option {k}; expected json or certificate"
  let mod ← getCurrentModule (errMsg := "#inveil_gen_theorems must be used inside a Veil module, after #gen_spec")
  let mod ← mod.ensureVerificationSpec stx
  -- Report missing local verification conditions before attempting the proofs.
  requireLocalVCs mod "#inveil_gen_theorems"
  -- Generating the VCs was elaboration; discharging and declaring them is proving.
  let signalled ← markProving "proving"
  let start ← IO.monoMsNow
  -- Each VC still to discharge is tried without and then with finite model finding.
  fmfPortfolio
  -- An attempt `#shrink_vc_premises` made with its own limit is ended past it, as
  -- `#harness_check` ends it (`enforceTimeLimit`); the others keep the solver's limit alone.
  let limits ← rungLimits.get
  let marginMs := harness.timeLimitMargin.get (← getOptions) * 1000
  -- A frame proof calls Kernel.check, which waits for earlier declarations.
  -- Finish that work before the first workers start their per-attempt clocks.
  let _ ← IO.wait (← getEnv).checked
  Verifier.startFiltered VCMetadata.isInduction
  -- A derived clause's VCs get their results from their sources' (`derive`).
  InVeil.startDerivedWatcher
  let readManager ← Verifier.captureVCManager
  repeat
    let mgr ← liftM readManager
    enforceTimeLimit mgr VCMetadata.isInduction limits none marginMs
    -- Veil's own wait can end while a VC's second attempt still runs (`harnessDone`).
    if harnessDone mgr VCMetadata.isInduction then break
    IO.sleep 50
  let _ ← Verifier.waitFilteredSync VCMetadata.isInduction
  let waited := (← IO.monoMsNow) - start
  let mgr ← Verifier.readVCManager
  -- One VC per (action, clause): the primary one if it is proven, else a proven alternative.
  let mut chosen : Std.HashMap (Name × Name) (VCId × InductionVCMetadata) := {}
  let mut all : Array (Name × Name) := #[]
  -- How the attempts at each (action, clause) no VC of which is proved ended, for its report.
  let mut attempts : Std.HashMap (Name × Name) (Array String) := {}
  let mut errors : Std.HashMap (Name × Name) (Array String) := {}
  for vcId in mgr.vcIdsInDependencyOrder VCMetadata.isInduction do
    let some vc := mgr.nodes[vcId]? | continue
    let .induction m := vc.metadata | continue
    let key := (m.action, m.property)
    unless all.contains key do all := all.push key
    if (mgr.provenWitness? vcId).isNone then
      attempts := attempts.insert key ((attempts.getD key #[]) ++ attemptsOf mgr vcId)
      errors := errors.insert key ((errors.getD key #[]) ++ (← attemptErrors mgr vcId))
      continue
    match chosen[key]? with
    | some (_, m') => if m'.kind != .primary && m.kind == .primary then chosen := chosen.insert key (vcId, m)
    | none => chosen := chosen.insert key (vcId, m)
  let axCache ← IO.mkRef ({} : NameMap (Array Name))
  -- The constant declared for each (action, clause), and whether it states the primary VC.
  let mut declared : Std.HashMap (Name × Name) (Name × Bool) := {}
  let derived := (← InVeil.derivedVCs.get).filter (·.managerId == mgr._managerId)
  let mut theorems := 0
  let mut axioms := 0
  let mut problems : Array String := #[]
  let mut notGenerated : Array Json := #[]
  -- Veil can fail to generate an action's VCs and still finish; never rely on it.
  let procs := mod.procedures.filter fun p => p.info matches .action _ _ | .initializer
  for p in procs do
    for a in mod.checkableInvariants do
      unless all.contains (p.name, a.name) do
        problems := problems.push s!"{p.name} / {a.name}: Veil generated no VC for it"
        notGenerated := notGenerated.push (vcEntry p.name a.name "no_vc")
  for key in all do
    let some (vcId, _) := chosen[key]?
      | problems := problems.push s!"{key.1} / {key.2}: not proved"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_proved"
          (", ".intercalate (attempts.getD key #[]).toList) (errors.getD key #[]))
        continue
    let some (vc, witness) := mgr.provenWitness? vcId | continue
    let witness ← liftTermElabM (instantiateMVars witness)
    let name ← InVeil.freshVCDeclarationName (mod.name ++ `inveil_vc) key.1 key.2
    let primary := (InVeil.alternativeIds mgr).contains vcId |> not
    -- A derived clause's VC (`derive`): its lemma applied to the theorems of its derivation goal and its
    -- sources, declared before it.
    if let some d := derived.find? (·.vc == vcId) then
      let some (impl, _) := declared[(InVeil.deriveAction, key.2)]?
        | problems := problems.push s!"{key.1} / {key.2}: its derivation goal derive/{key.2} is not declared"
          notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_proved" s!"derivation goal derive/{key.2}")
          continue
      let srcs := d.sources.map fun (s, _) => (s, declared[(key.1, s)]?)
      if let some (s, _) := srcs.find? fun (_, c) => !(c matches some (_, true)) then
        problems := problems.push s!"{key.1} / {key.2}: derived from {s}, whose VC here is not declared in its primary form"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_proved" s!"derived from {s}")
        continue
      try
        liftTermElabM do
          let ty ← vc.toVCStatement.type
          let value := mkAppN (Lean.mkConst d.lemmaName) (#[Lean.mkConst impl] ++ srcs.filterMap (·.2.map (Lean.mkConst ·.1)))
          addCheckedVC (Declaration.thmDecl (mkTheoremValEx name [] ty value []))
      catch ex =>
        let detail ← ex.toMessageData.toString
        problems := problems.push s!"{key.1} / {key.2}: {name} is not declared ({detail})"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_declared" detail)
        continue
      declared := declared.insert key (name, primary)
      theorems := theorems + 1
      continue
    if !witness.hasSorry then
      -- Checked before it is declared: a refused proof leaves no constant behind.
      if ← liftCoreM <| dependsOnSorry axCache witness then
        problems := problems.push s!"{key.1} / {key.2}: its proof depends on `sorry`"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "sorry")
        continue
      try addVCTheorem name vc witness
      catch ex =>
        let detail ← ex.toMessageData.toString
        problems := problems.push s!"{key.1} / {key.2}: {name} is not declared ({detail})"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_declared" detail)
        continue
      declared := declared.insert key (name, primary)
      theorems := theorems + 1
    else
      -- The witness has a `sorry`: accept it only if it is the trusted answer of an SMT discharger.
      let some vcNode := mgr.nodes[vcId]? | continue
      let some succ := vcNode.successful | continue
      let fromSmt := match mgr._dischargerResults[(vcId, succ)]?, vcNode.dischargers[succ]? with
        | some (.proven _ (some (.«unsat» _)) _), some d => !d.isInteractive
        | _, _ => false
      unless fromSmt do
        problems := problems.push s!"{key.1} / {key.2}: its proof contains `sorry` and is not an SMT answer"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "sorry")
        continue
      try
        let hash ← addVCAxiom name vc
        liftCoreM <| registerSmtVCAxiom { name := name, veilModule := mod.name, vc := vc.name, typeHash := hash }
      catch ex =>
        let detail ← ex.toMessageData.toString
        problems := problems.push s!"{key.1} / {key.2}: {name} is not declared ({detail})"
        notGenerated := notGenerated.push (vcEntry key.1 key.2 "not_declared" detail)
        continue
      declared := declared.insert key (name, primary)
      axioms := axioms + 1
  modifyEnv fun env => InVeil.vcDeclarations.addEntry env (mod.name, declared.map fun _ (name, _) => name)
  let total := (← IO.monoMsNow) - start
  let summary := s!"#inveil_gen_theorems in {mod.name}: {all.size} VCs, {theorems} theorems, \
    {axioms} SMT VC axioms; dischargers {waited} ms, total {total} ms"
  if json then
    IO.println (Json.mkObj [("kind", "gen_theorems"), ("module", toJson mod.name.toString),
      ("result", if notGenerated.isEmpty then "proved" else "incomplete"),
      ("vcs", toJson all.size), ("theorems", toJson theorems), ("smt_axioms", toJson axioms),
      ("not_generated", toJson notGenerated)]).compress
  -- A lost start leaves the proving unmeasured: say so rather than `proved`.
  discard <| markProving (if signalled then "proved" else "unsignalled")
  if problems.isEmpty then logInfo summary
  else logWarning m!"{summary}\nNot generated ({problems.size}):\n{"\n".intercalate (problems.toList.map ("  " ++ ·))}"

  if let some name := certificate then
    unless notGenerated.isEmpty do
      throwErrorAt name "cannot assemble {name} with {notGenerated.size} missing verification conditions"
    elabCommand (← `(#register_module))
    elabCommand (← `(#chain_certificate $name:ident : $(mkIdent mod.name)))

end InVeil.GenTheorems
