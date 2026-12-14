import VeilHarness.ModelNames
import VeilHarness.QuietGrind
import Veil
import VeilRefinement.FiniteFields
import VeilRefinement.AssumptionWitness
import Lean.Util.CollectAxioms
import VeilHarness.Derive
import VeilHarness.WorkerProof
import VeilHarness.ReplayTime
import VeilHarness.Smgmt

/- Structured snapshots of Veil's existing VC manager for headless agents.
   This uses the same obligations and dischargers as #check_invariants. -/
open Lean Elab Command
open Veil

/- ## Both finite-model-find settings for every goal

cvc5's finite model finding (`veil.smt.finiteModelFind`) settles some goals
and stalls on others: with it, a counterexample over an uninterpreted sort and
some proofs come within the timeout; without it, other proofs come in seconds
that time out with it. So every automatic attempt at an induction VC is made
twice, first without it, then with it, as two dischargers of the VC
(`_fmf_off`, `_fmf_on`). Veil's VC manager starts a VC's next discharger only
after the last one ended `unknown` or in an error, and keeps each one's
result, and its solver answers, apart: a goal either attempt proves is
proven, a counterexample belongs to the attempt that found it, and a goal
both leave undecided keeps both reasons. One discharger trying the settings
in turn (`first | … | …`) would not do: Veil reads all the solver answers of
one discharger together and ranks `unknown` above `unsat`, so a goal the
second setting proves would read `unknown`.

`set_option harness.fmf "off"` (or `"on"`) makes one attempt per goal, with
that setting only: for measurements that compare solver strategies, where a
second attempt would repeat the strategy's work. Checks keep the default,
`"portfolio"`. -/

register_option harness.fmf : String := {
  defValue := "portfolio"
  descr := "The finite-model-find settings the harness gives each induction goal's automatic \
    attempts: `portfolio` (two attempts, without and then with finite model finding), \
    `off` or `on` (one attempt, with that setting only)."
}

/- ## The primary VC only

Veil states each action goal twice: as its primary VC (the WP form, or the
transition-relation form for an action written as a `transition`) and as an
alternative in the other form, which the VC manager wakes when the primary
ends in anything but `proven`. In an invariant check the alternative is the
same goal in another encoding: it rarely decides what the primary left
undecided, it runs again after every counterexample the primary found, to
find the same one, and on a goal the primary leaves undecided its case
splits, one solver query each, can take many times the solver timeout. So an
induction goal keeps only its primary VC. -/

/- lean-smt orders declarations by hashes of local identifiers. Each
attempt uses its own name generator. Renumber the selected hypotheses
after simplification to stabilize the order of the solver input. -/

/-- The attempt's fresh names from here on come from a generator of its own. -/
elab "harness_fresh_names" : tactic =>
  Lean.setNGen { namePrefix := `_harness_attempt, idx := 1 }

initialize registerTraceClass `harness.renumber

open Lean Elab Tactic Meta in
/-- Every local of the goal reverted and introduced again, under the same names, from a name
generator of its own (see above): the ids the solver's translation sees are a function of the
goal's context alone, not of what the attempt did to reach it. Renumbering never costs a proof:
where it cannot be done (`revert` or `introNP` throws), the goal
is left as it was, and only `trace.harness.renumber` says so. -/
elab "harness_renumber" : tactic => do
  if (← getUnsolvedGoals).isEmpty then return
  let saved ← saveState
  try
    setNGen { namePrefix := `_harness_smt, idx := 1 }
    liftMetaTactic fun g => g.withContext do
      let fvars := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d.fvarId
      let (reverted, g) ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
      let (_, g) ← g.introNP reverted.size
      return [g]
  catch ex =>
    saved.restore
    trace[harness.renumber] "the goal is left as it was: {ex.toMessageData}"

register_option harness.renumberSmtLocals : Bool := {
  defValue := false
  descr := "Renumber the simplified SMT goal's local declarations before translation."
}

/-- Renumber after Veil simplifies and introduces the query's local variables. An SMT failure
ends this attempt with the recorded limit; Lean must not retry via the other elaborator. -/
@[no_fallback, tactic Smt.Tactic.smt]
private def elabRenumberedSmt : Lean.Elab.Tactic.Tactic := fun stx => do
  unless harness.renumberSmtLocals.get (← getOptions) do throwUnsupportedSyntax
  Lean.Elab.Tactic.evalTactic (← `(tactic| harness_renumber))
  Smt.Tactic.evalSmt stx

register_option harness.smgmt : Bool := {
  defValue := false
  descr := "Use smgmt for a proof-only premise sweep or its replay."
}

register_option harness.handSmgmtSeconds : Nat := {
  defValue := 10
  descr := "The wall-clock budget of `inveil_smgmt` outside a smgmt rung (a hand proof's); a certificate replay raises it."
}

open Lean Elab Tactic Meta in
/-- Reconstruct with the pinned cvc5 executable and one solver. Check the
resulting term before a worker can publish a proof or Beam can report a close. -/
elab "inveil_smgmt" : tactic => do
  let some path ← IO.getEnv "SMT_CVC5_PATH"
    | throwError "inveil_smgmt: the checker needs Lake's bundled cvc5 executable"
  unless ← (System.FilePath.mk path).pathExists do
    throwError "inveil_smgmt: bundled cvc5 is missing at {path}"
  let goal ← getMainGoal
  let env ← getEnv
  let opts ← getOptions
  let seconds := if harness.smgmt.get opts then veil.smt.timeout.get opts else InVeil.replayTime opts (harness.handSmgmtSeconds.get opts)
  let resources := if harness.smgmt.get opts then veil.smt.rlimit.get opts else 3000000
  -- The smgmt profile in `smt_cache.smgmt_profile` identifies these settings.
  let config (o : Options) : Options := o
    |> (Smgmt.smt.trust.set · false)
    |> (Smgmt.smt.portfolio.set · false)
    |> (Smgmt.smt.pipeline.set · "split")
    |> (Smgmt.smt.reconstruction.set · "instances")
    |> (Smgmt.smt.mapSkolems.set · false)
    |> (Smgmt.smt.proofInstances.set · false)
    |> (Smgmt.smt.solver.set · "cvc5")
    |> (Smgmt.smt.timeout.set · seconds)
    |> (Smgmt.smt.budget.set · seconds)
    -- The branches setting of Lean 4.37 is unavailable in the pinned Lean 4.35.
    |> (Smgmt.smt.grindLimits.set · "(liaSteps := 1000000) (instances := 20000) (gen := 32)")
    |> (Smgmt.smt.solverArgs.set · s!"--seed=0 --sat-random-seed=0 --rlimit-per={resources}")
    |> (Smgmt.smt.dump.set · "")
  withOptions config do
    evalTactic (← `(tactic| smgmt))
  goal.withContext do
    let proof ← inlineFreshProofs env (.mvar goal) (rec := true)
    if proof.hasMVar || proof.hasSorry then throwError "inveil_smgmt: incomplete proof"
    if let .error ex := Kernel.check (← getEnv) (← getLCtx) proof then
      throwError "inveil_smgmt: Lean rejected the reconstructed proof\n{ex.toMessageData opts}"

/-- Scoped to a smgmt rung. A failed proof attempt ends the rung. -/
@[no_fallback, tactic Veil.veil_smt]
private def elabSmgmtRung : Lean.Elab.Tactic.Tactic := fun _ => do
  unless harness.smgmt.get (← getOptions) do throwUnsupportedSyntax
  Lean.Elab.Tactic.evalTactic (← `(tactic| harness_renumber; inveil_smgmt))

/-- Veil's `veil_solve_wp` (the term of an induction goal's own attempt) with the
clauses the solver cannot take set aside first: on a goal with a local form,
`veil_apply_local_wp`, `harness_split_clauses`, then `harness_solve_wplo`;
on any other, Veil's own route for it. A probe, as Veil's: a
failure after the local form was taken is the attempt's, never a second
attempt by the other route. -/
syntax (name := harnessSolveWp) "harness_solve_wp" : tactic

/-- `term`, a discharger's term, with its Veil solver call (`by veil_solve_wp`,
or with `tr` also `by veil_solve_tr`) replaced by `attempt`; none when it has
none. The call is the whole term, or, under `prove_on_instantiation`, the
proof of the goal on the module with the parameters SMT does not see left
abstract, which the term then applies to the instantiation: replacing the
call keeps that, so an attempt never puts the instantiation before SMT. -/
def replaceVeilSolve (term attempt : Term) (tr : Bool) : CommandElabM (Option Term) := do
  let found ← IO.mkRef false
  let replaced ← term.raw.replaceM fun stx => do
    match (⟨stx⟩ : Term) with
    | `(by veil_solve_wp) => found.set true; return some attempt.raw
    | `(by veil_solve_tr) => if tr then found.set true; return some attempt.raw else return none
    | _ => return none
  return if ← found.get then some ⟨replaced⟩ else none

/-- The term of an attempt from every clause: Veil's own `term` for the goal,
with `harness_solve_wp` for its `veil_solve_wp`. -/
def harnessOwnTerm (term : Term) : CommandElabM Term := do
  if let some t ← replaceVeilSolve term (← `(term| by harness_fresh_names; harness_solve_wp)) false then
    return t
  `(term| by harness_fresh_names; exact $term)

/-- The term of an attempt at a derivation's goal from only its sources `cs`: its own term
(`harnessOwnTerm`), with `harness_derive_smt [cs]` for its `harness_derive_smt`. -/
def harnessDeriveTerm (term : Term) (cs : Array Name) : CommandElabM Term := do
  let found ← IO.mkRef false
  let keep ← `(tactic| harness_derive_smt [$(cs.map mkIdent),*])
  let replaced ← term.raw.replaceM fun stx => do
    if stx.getKind == ``InVeil.harnessDeriveSmt then found.set true; return some keep.raw else return none
  unless ← found.get do
    throwError "#harness_check: the attempt at a derivation's goal has no harness_derive_smt to narrow"
  harnessOwnTerm ⟨replaced⟩

/-- A VC's automatic attempts as the harness makes them over: Veil's frame proof
(`veil_frame`, the attempt named `…_FRAME`), if any, and the solver attempts.
Veil's `grind` fallback (`…_GRIND`) is left out: the harness does not run it.
None when an attempt has no term. -/
def harnessTerms (vc : VerificationCondition VCMetadata SmtResult) : Option (Option Term × Array Term) := do
  let mut frame := none
  let mut solver := #[]
  for d in vc.dischargers do
    let term ← d.term
    let name := d.id.name.toString
    if name.endsWith "_FRAME" then frame := some term
    else unless name.endsWith "_GRIND" do solver := solver.push term
  return (frame, solver)

/-- `mgr` with Veil's frame proof `frame` as the first attempt at `vcId`, when
there is one: `…_FRAME`, or `…_<tag>_FRAME` for the rung `tag` it is made for
(`harnessRungs`). It calls no solver, so it is made once, whatever
`harness.fmf` says. As in Veil (`addProofDischarger`), a frame proof that
fails is inconclusive: the goal's status is then its solver attempts'. -/
def addFrameAttempt (mgr : VCManager VCMetadata SmtResult) (vcId : VCId) (frame : Option Term)
    (tag : String := "") : CommandElabM (VCManager VCMetadata SmtResult) := do
  let some term := frame | return mgr
  mgr.addProofDischarger vcId term (if tag.isEmpty then "FRAME" else s!"{tag}_FRAME")

/-- Whether the harness has made `vc`'s attempts over (`fmfPortfolio`, `harnessRungs`): it has a
solver attempt of the harness's (`…_fmf_off`, `…_fmf_on`), or a frame attempt (`…_FRAME`) and no
`grind` one (`…_GRIND`), which Veil gives every invariant VC it frames and the harness leaves out. A
replayed entry's rung can have the frame attempt alone. -/
def harnessMadeOver (vc : VerificationCondition VCMetadata SmtResult) : Bool :=
  let names := vc.dischargers.map (·.id.name.toString)
  names.any (fun n => n.endsWith "_fmf_off" || n.endsWith "_fmf_on")
    || (names.any (·.endsWith "_FRAME") && !names.any (·.endsWith "_GRIND"))

/-- The VCs of `mgr` with an attached (`@[veil]`) proof. Veil keeps a registered
proof beside the manager and joins it to a VC only in the view a reader takes
(`Verifier.readVCManager`), so the manager a command changes
(`Verifier.withVCManager`) does not show it. Read from the registrations, never
waiting for a proof. -/
def handProved [Monad m] [MonadEnv m] (mgr : VCManager VCMetadata SmtResult) : m (Std.HashSet VCId) := do
  let registered := (Verifier.interactiveRegistrationsExt.getState (← getEnv))[mgr._managerId]?.getD #[]
  return registered.foldl (fun found (d, _) => found.insert d.id.vcId) {}

/-- Whether `vcId` can leave `mgr` without a trace: it has no interactive
proof (`proved`: `handProved`), no discharger of it has started, and no VC
depends on it. -/
def removableVC (mgr : VCManager VCMetadata SmtResult) (proved : Std.HashSet VCId) (vcId : VCId) : Bool :=
  match mgr.nodes[vcId]? with
  | none => false
  | some vc =>
    !vc.dischargers.any (·.isInteractive) && !proved.contains vcId
      && vc.dischargers.all (fun d => mgr.dischargerStatus vc d matches .notStarted)
      && (mgr.downstream[vcId]?.getD {}).isEmpty

/-- `mgr` without the VC `vcId`, which leaves no trace: not in `nodes` (nor in
the results), not in the dependency maps (a VC finishing updates its
dependents' in-degrees and gives up at one it cannot find), not in the dormant
set (`isDone` counts the finished and the dormant VCs against `nodes`) or the
enabled set. Its entry in `alternativeVCs`, as a primary or as an alternative,
is the caller's to drop. Only for a VC `removableVC` allows. -/
def removeVC (mgr : VCManager VCMetadata SmtResult) (vcId : VCId) : VCManager VCMetadata SmtResult := Id.run do
  let mut downstream := mgr.downstream.erase vcId
  for parent in mgr.upstream[vcId]?.getD {} do
    if let some dependents := downstream[parent]? then
      downstream := downstream.insert parent (dependents.erase vcId)
  return { mgr with
    nodes := mgr.nodes.erase vcId
    upstream := mgr.upstream.erase vcId
    inDegree := mgr.inDegree.erase vcId
    downstream := downstream
    dormantVCs := mgr.dormantVCs.erase vcId
    enabledVCs := mgr.enabledVCs.erase vcId }

/-- `mgr` without the alternative of any induction VC, unless that alternative
has an interactive proof, has started, or is a dependency of another VC
(`removableVC`), and not under its primary in `alternativeVCs`, so nothing
wakes it. A second call finds nothing to remove. -/
def primaryOnly (mgr : VCManager VCMetadata SmtResult) : CommandElabM (VCManager VCMetadata SmtResult) := do
  let mut mgr := mgr
  let proved ← handProved mgr
  for (primary, alternatives) in mgr.alternativeVCs.toArray do
    let some vc := mgr.nodes[primary]? | continue
    unless vc.metadata matches .induction _ do continue
    let mut kept := #[]
    for alt in alternatives do
      unless mgr.nodes.contains alt do continue
      if removableVC mgr proved alt then
        mgr := removeVC mgr alt
      else
        kept := kept.push alt
    mgr := { mgr with alternativeVCs :=
      if kept.isEmpty then mgr.alternativeVCs.erase primary else mgr.alternativeVCs.insert primary kept }
  return mgr

/-- How the harness names a VC's action and property to its caller: as their
JSON in Veil's results (`ToJson InductionVCMetadata`). -/
def nameKey (n : Name) : String :=
  match toJson n with
  | .str s => s
  | j => j.compress

/-- The primary induction VCs of `mgr`: those that are no other's alternative. -/
def primaryInductionVCs (mgr : VCManager VCMetadata SmtResult) : Array (VCId × InductionVCMetadata) :=
  let alternatives := mgr.alternativeVCs.fold (init := (∅ : Std.HashSet VCId))
    fun acc _ alts => alts.foldl (·.insert ·) acc
  mgr.nodes.toArray.filterMap fun (vcId, vc) =>
    match vc.metadata with
    | .induction i => if alternatives.contains vcId then none else some (vcId, i)
    | _ => none

/-- `mgr` with only the induction goals `keep` selects, by action and
property, and every goal with an interactive proof: each other goal, its
primary VC and its alternatives, is removed (`removeVC`) before any discharger
of it starts, so it costs nothing more. A goal that cannot leave without a
trace (`removableVC`: an interactive proof, a started discharger, a
dependent) stays whole, until its dependents leave: removal repeats until
nothing more leaves (an unselected derived VC, then its unselected sources). -/
def selectVCs (mgr : VCManager VCMetadata SmtResult) (proved : Std.HashSet VCId)
    (keep : String → String → Bool) : VCManager VCMetadata SmtResult := Id.run do
  let mut mgr := mgr
  let mut changed := true
  while changed do
    changed := false
    for (vcId, i) in primaryInductionVCs mgr do
      if keep (nameKey i.action) (nameKey i.property) then continue
      let group := #[vcId] ++ (mgr.alternativeVCs[vcId]?.getD #[]).filter mgr.nodes.contains
      unless group.all (removableVC mgr proved) do continue
      for member in group do
        mgr := removeVC mgr member
      mgr := { mgr with alternativeVCs := mgr.alternativeVCs.erase vcId }
      changed := true
  return mgr

/-- Elapsed wall seconds of each lean-smt solver call made by a discharger.
The solver trace measures parsing and solving together, after Lean translates the query. -/
initialize queryTimes : IO.Ref (Std.HashMap Name (Array Float)) ← IO.mkRef {}

private partial def smtQueryTimes (msg : MessageData) : Array Float :=
  match msg with
  | .withContext _ inner | .withNamingContext _ inner => smtQueryTimes inner
  | .trace data _ children =>
    if data.cls == `smt.solve && data.startTime > 0 then #[data.stopTime - data.startTime]
    else children.flatMap smtQueryTimes
  | _ => #[]

open Lean.Elab.Tactic in
elab "harness_measure_queries" tac:tacticSeq : tactic => do
  let opts ← getOptions
  let stream := Smt.asyncState.getState (← getEnv)
  -- An explicit trace request keeps its own options and output.
  if opts.hasTrace || stream.ch.isNone then
    evalTactic tac
    return
  let saved ← getTraceState
  let profiling := trace.profiler.threshold.set (trace.profiler.set opts true) 1000000000
  try
    withTheReader Core.Context (fun ctx => { ctx with options := profiling.setBool `trace.smt.solve true }) <|
      evalTactic tac
  finally
    let traces := (← getTraceState).traces
    let times := ((traces.toArray.extract saved.traces.size).flatMap fun t => smtQueryTimes t.msg)
    queryTimes.modify fun known => known.insert stream.name times
    setTraceState saved

/-- Each induction goal reduced to its primary VC (`primaryOnly`); then each
induction VC with no interactive proof and no discharger started: its
automatic dischargers, each made twice, without and then with finite model
finding (once, with one setting, under `harness.fmf "off"` or `"on"`). The
others are left as they are, and so is a VC this has already made over, so that
a second call adds no attempt. -/
def fmfPortfolio : CommandElabM Unit := withScope (fun sc =>
    { sc with opts := veil.smt.timeout.set sc.opts (InVeil.replayTime sc.opts (veil.smt.timeout.get sc.opts)) }) do
  let settings ← match harness.fmf.get (← getOptions) with
    | "portfolio" => pure [false, true]
    | "off" => pure [false]
    | "on" => pure [true]
    | other => throwError "harness.fmf is \"portfolio\", \"off\" or \"on\", not {repr other}"
  Verifier.withVCManager fun ref => do
    let mut mgr ← primaryOnly (← ref.get)
    let proved ← handProved mgr
    for (vcId, vc) in mgr.nodes.toArray do
      let .induction i := vc.metadata | continue
      if vc.dischargers.isEmpty || vc.dischargers.any (·.isInteractive) || proved.contains vcId then continue
      -- A derived clause's VC is never attempted (`InVeil.wireDerived`).
      if InVeil.isDerivedVC vc then continue
      if harnessMadeOver vc then continue
      unless vc.dischargers.all (fun d => mgr.dischargerStatus vc d matches .notStarted) do continue
      let some (frame, terms) := harnessTerms vc | continue
      mgr := { mgr with nodes := mgr.nodes.insert vcId { vc with dischargers := #[] } }
      mgr ← addFrameAttempt mgr vcId frame
      for term in terms do
        let term ← harnessOwnTerm term
        let term ← `(term| by harness_measure_queries (exact $term))
        for fmf in settings do
          mgr ← withScope (fun sc => { sc with opts := veil.smt.finiteModelFind.set sc.opts fmf }) <|
            mgr.mkAddDischarger vcId
              (VCDischarger.fromTerm term i.action (nameSuffix := if fmf then "_fmf_on" else "_fmf_off"))
    ref.set mgr

/-- `#harness_fmf_portfolio`: `fmfPortfolio`, before a `#check_invariants`
or `#check_action` starts the dischargers. -/
elab "#harness_fmf_portfolio" : command => fmfPortfolio

/-- Every VC matching `filter` finished (`isDoneFiltered`), and the result of
every discharger of theirs that started recorded, all read from the one
snapshot `mgr`. Veil's VC manager can count a VC finished too early: when a
discharger's result is published but not yet recorded, filling the pool for
another VC can already start the VC's next discharger, and recording the
result then finds that one running, takes it for "no discharger left", and
closes the VC with the results so far. Recording the next discharger's
result closes it again, rightly; until then its result is not recorded, so
this is false. (A discharger's live `status` would not do: it turns finished
when the result is published, before the snapshot shows it recorded.) A VC
with an interactive proof is left to Veil: it ignores, and never records, the
results of that VC's automatic dischargers. Before `fmfPortfolio` no
induction VC had two dischargers, and this could not happen. -/
def harnessDone (mgr : VCManager VCMetadata SmtResult) (filter : VCMetadata → Bool) : Bool :=
  mgr.isDoneFiltered filter && mgr.nodes.toArray.all fun (vcId, vc) =>
    !filter vc.metadata || vc.hasInteractiveDischarger || vc.dischargers.all fun d =>
      d.task.isNone || mgr._dischargerResults.contains (vcId, d.id.dischargerId)

/- ## A hard time limit per attempt

`veil.smt.timeout` is cvc5's own limit (`tlimit-per`), and cvc5 checks it only
between steps: one E-matching step can run for many minutes past it,
inside the in-process solver call, which Lean cannot interrupt (see
`Discharger.cancelTk`). So `#harness_check` bounds each automatic attempt
itself: past the attempt's wall limit and `harness.timeLimitMargin`, it sets the attempt's cancellation token, which stops those
phases, and publishes the attempt's result, `unknown` for `TIME_LIMIT`, as the
attempt itself would. The VC's next attempt and the rest of the check go on.

A solver call stuck that way keeps its seat in Veil's pool until the task
exits. When cancelled tasks occupy the whole pool and another attempt is ready,
a supervised check asks its parent for a replacement. It can also reclaim stalled
tasks under memory pressure. Once the manager and frontend have their results,
Lean reports normally and exits with its worker threads. -/

register_option harness.timeLimitMargin : Nat := {
  defValue := 10
  descr := "Seconds an automatic attempt at an induction goal may run past its wall limit \
    before `#harness_check` ends it as `unknown` (`TIME_LIMIT`)."
}

/-- End, as `unknown` for `TIME_LIMIT`, every automatic attempt at a VC
matching `filter` that has run longer than its limit and `marginMs` without a
result: its whole-attempt limit in `limits` (seconds, by discharger name: an attempt
the harness made with a limit of its own, `harnessRungs`), else `defaultSecs`;
with no `defaultSecs`, only the attempts `limits` names. -/
def enforceTimeLimit (mgr : VCManager VCMetadata SmtResult) (filter : VCMetadata → Bool)
    (limits : Std.HashMap Name Nat) (defaultSecs : Option Nat) (marginMs : Nat)
    (onTimeout : Discharger SmtResult → Nat → BaseIO Unit := fun _ _ => pure ()) : BaseIO Unit := do
  let now ← IO.monoMsNow
  for (vcId, vc) in mgr.nodes do
    if !filter vc.metadata || mgr.dormantVCs.contains vcId then continue
    for d in vc.dischargers do
      if d.isInteractive || !(mgr.dischargerStatus vc d matches .running) then continue
      if ← IO.hasFinished d.resultPromise.result? then continue
      let some start ← d.startTime | continue
      let some secs := limits[d.id.name]? <|> defaultSecs | continue
      if now - start > secs * 1000 + marginMs then
        d.cancelTk.set
        onTimeout d (now - start)
        publishDischargerResult d.resultPromise vcManagerCh d.id
          (.unknown (some (.unknown #["TIME_LIMIT"])) (now - start))

private structure CancelledAttempt where
  name : String
  task : SnapshotTreeTask
  elapsed : Nat
  cancelledAt : Nat
  awaitedByFrontend : Bool

register_option harness.workerCancelGraceMs : Nat := {
  defValue := 30000
  descr := "Milliseconds a cancelled attempt may keep its worker before a supervised check restarts it."
}

private structure SavedAttempt where
  name : String
  result : Json
  witness : Option Json := none
  querySeconds : Array Float := #[]
  deriving ToJson, FromJson

private structure WorkerCheckpoint where
  stalled : Array (String × Nat) := #[]
  attempts : Array SavedAttempt := #[]
  models : Array (String × Json) := #[]
  deriving Inhabited, ToJson, FromJson

private def readWorkerCheckpoint (directory : System.FilePath) : IO WorkerCheckpoint := do
  let file := directory / "checkpoint.json"
  if !(← file.pathExists) then return default
  IO.ofExcept <| (← IO.FS.readFile file) |> Json.parse |>.bind fromJson?

private def restoredResult (vc : VCStatement) (entry : SavedAttempt) : CommandElabM (Option (DischargerResult SmtResult)) := do
  let result := entry.result
  let time ← IO.ofExcept <| result.getObjValAs? Nat "time"
  match ← IO.ofExcept <| result.getObjValAs? String "status" with
  | "proven" =>
    let some stored := entry.witness | return none
    let witness ← IO.ofExcept <| InVeil.workerProofFromJson? stored
    let valid ← try
      liftTermElabM do
        if witness.hasFVar || witness.hasMVar || witness.hasSyntheticSorry then return false
        let .ok inferred := Kernel.check (← getEnv) {} witness | return false
        Meta.isDefEq inferred (← vc.type)
      catch _ => pure false
    return if valid then some (.proven (some witness) none time) else none
  | "disproven" => return some (.disproven none time)
  | "unknown" =>
    let reasons := (result.getObjVal? "data" >>= (·.getObjValAs? (Array String) "reasons")).toOption
    return some (.unknown (reasons.map SmtResult.unknown) time)
  | "error" =>
    let errors ← IO.ofExcept <| result.getObjValAs? (Array Json) "exceptions"
    return some (.error (errors.map fun error => (.error .missing (toMessageData error.compress), error)) time)
  | _ => throwError "invalid result in solver worker checkpoint"

/-- Restore the scheduler's ledger and keep the original JSON for solver data
such as counterexamples. Derived goals still have the checked proof witnesses
they need, and a witness that does not check in the rebuilt model is rerun. -/
private def restoreWorkerCheckpoint (checkpoint : WorkerCheckpoint) : CommandElabM (Std.HashMap String SavedAttempt) := do
  let attempts := Std.HashMap.ofList <| checkpoint.attempts.toList.map fun a => (a.name, a)
  let stalled := Std.HashMap.ofList checkpoint.stalled.toList
  Verifier.withVCManager fun ref => do
    let mut mgr ← ref.get
    let mut restored : Std.HashMap String SavedAttempt := {}
    for (_, vc) in mgr.nodes do
      for d in vc.dischargers do
        if d.isInteractive || d.task.isSome then continue
        let name := d.id.name.toString
        if let some elapsed := stalled[name]? then
          mgr ← mgr.recordDischargerResult d.id (.unknown (some (.unknown #["TIME_LIMIT"])) elapsed)
        else if let some entry := attempts[name]? then
          if let some result ← restoredResult vc.toVCStatement entry then
            mgr ← mgr.recordDischargerResult d.id result
            restored := restored.insert name entry
    ref.set mgr
    queryTimes.modify fun times => restored.fold (init := times) fun acc name entry =>
      if entry.querySeconds.isEmpty then acc else acc.insert (Name.mkSimple name) entry.querySeconds
    return restored

private def savedAttemptData (backend : Json) (restored : Std.HashMap String SavedAttempt) : Json := Id.run do
  if restored.isEmpty then return backend
  let .ok vcs := backend.getObjValAs? (Array Json) "vcs" | return backend
  return backend.setObjVal! "vcs" <| toJson <| vcs.map fun vc => Id.run do
    let .ok timing := vc.getObjVal? "timing" | return vc
    let .ok attempts := timing.getObjValAs? (Array Json) "dischargers" | return vc
    let attempts := attempts.map fun attempt => Id.run do
      let .ok name := attempt.getObjValAs? String "name" | return attempt
      let some saved := restored[name]? | return attempt
      return attempt.setObjVal! "result" saved.result
    return vc.setObjVal! "timing" (timing.setObjVal! "dischargers" (toJson attempts))

private def saveWorkerCheckpoint (directory : System.FilePath) (mgr : VCManager VCMetadata SmtResult)
    (restored : Std.HashMap String SavedAttempt) (stalled : Array CancelledAttempt)
    (models : Array (String × Json)) (reason : String) : IO Unit := do
  let measured ← queryTimes.get
  let mut attempts := #[]
  for (_, vc) in mgr.nodes do
    for d in vc.dischargers do
      if d.isInteractive then continue
      let .finished result := mgr.dischargerStatus vc d | continue
      let name := d.id.name.toString
      if let some saved := restored[name]? then
        attempts := attempts.push saved
      else
        let witness := match result with
          | .proven (some proof) _ _ => some (InVeil.workerProofToJson proof)
          | _ => none
        attempts := attempts.push ⟨name, toJson result, witness, measured[d.id.name]?.getD #[]⟩
  let checkpoint : WorkerCheckpoint := ⟨stalled.map (fun a => (a.name, a.elapsed)), attempts, models⟩
  let temporary := directory / "stalled.json.tmp"
  IO.FS.writeFile temporary ((toJson checkpoint).setObjVal! "reason" (toJson reason)).compress
  IO.FS.rename temporary (directory / "stalled.json")

/-- `results` with the time of each attempt that has published its result but
that the manager has not taken in yet. Veil reports such an attempt as running
and without a time, so a reader of the progress file that measures a running
attempt from its start would see it run long after it ended. -/
def publishedTimes (mgr : VCManager VCMetadata SmtResult)
    (results : VerificationResults VCMetadata SmtResult) : BaseIO (VerificationResults VCMetadata SmtResult) := do
  let vcs ← results.vcs.mapM fun result => do
    let some vc := mgr.nodes[result.id]? | return result
    let dischargers ← result.timing.dischargers.mapM fun data => do
      let some d := vc.dischargers[data.id]? | return data
      let published := d.resultPromise.result?
      if data.time.isNone && (← IO.hasFinished published) then
        return { data with time := published.get.map (·.time) }
      return data
    return { result with timing := { result.timing with dischargers } }
  return { results with vcs }

/-- The wall limits of the attempts `#shrink_vc_premises` made (`harnessRungs`), by
discharger name: `#inveil_gen_theorems` ends each past its limit, as `#harness_check`
does (`enforceTimeLimit`). -/
initialize rungLimits : IO.Ref (Std.HashMap Name Nat) ← IO.mkRef {}

/- ## Goals as their theorems

Veil gives an induction goal no discharger proved as the stub
`prove_veil_invariant_goal <action> <property> using <style> by sorry`, a
command that runs `unveil` before the proof: the proof then gets the clauses
unfolded, and `unveil_named` cannot tell which hypothesis is which clause. The
harness gives such a goal as the theorem its VC states,
`@[veil] theorem … := by unveil_named; sorry`, as Veil did before the stub: the
statement `export_goal` exports, whose proof starts from the goal itself.

A goal a discharger proved, Veil gives as its theorem with the discharger's
term for its proof. The harness gives it with `by unveil_named; sorry` too:
`export_goal` takes the statement as the text before the last ` :=`, and a
discharger's term can have a ` :=` of its own (under `prove_on_instantiation`,
`have __veil_generic_vc : … := …`), which put the cut inside the proof. -/

private def inductionTheoremText (vc : VerificationCondition VCMetadata SmtResult) : CoreM String := do
  let unveilNamed : TSyntax `tactic := ⟨mkIdent `unveil_named⟩
  let cmd ← `(command| theorem $(mkIdent vc.name) $(vc.params)* : $(vc.statement) := by
    $unveilNamed:tactic
    sorry)
  let fmt ← Lean.PrettyPrinter.ppCommand cmd
  return s!"@[veil]\n{fmt.pretty}"

/-- An induction goal's theorem with `unveil_named; sorry`, and other theorem text as Veil gives it. -/
def goalsAsTheorems (mgr : VCManager VCMetadata SmtResult)
    (results : VerificationResults VCMetadata SmtResult) : CoreM (VerificationResults VCMetadata SmtResult) := do
  let vcs ← results.vcs.mapM fun result => do
    let some vc := mgr.nodes[result.id]? | return result
    unless vc.metadata matches .induction _ do
      return { result with theoremText := some (← mkTheoremText vc) }
    return { result with theoremText := some (← inductionTheoremText vc) }
  return { results with vcs }

/- ## The local form of the action goals

`#gen_spec` builds, for the invariant conjunction, a `LocalRProp` instance
and its simplified core (`Invariants.core_simplified_eq`), and from them the
bridge theorem through which `veil_solve_wp` proves an action goal over the
state's fields. When that fails (typically Veil's typeclass search over a
large conjunction runs out of heartbeats), Veil only warns, and every action
goal falls back to a route that leaves the representation parameters
(`χ : State.Label → Type`, ...) in the goal: lean-smt refuses each one with
`cannot translate Type`, and the check reports every action goal in error
for a reason that does not name the cause. -/

/-- The limits `#gen_spec` runs under. The typeclass search over the invariant
conjunction is nested once per clause, and both it and the whole command grow
with the square of the clause count: past some 55 clauses the search outruns
Lean's default `synthInstance.maxHeartbeats`, and at some 170 the command
outruns the `maxHeartbeats` a `veil module` sets. The search is unbounded (the
command's heartbeats still bound it), and the command gets 4000000 heartbeats
(some 480 clauses' worth) unless the model gave it more (or no limit, 0). -/
def genSpecLimits (opts : Options) : Options :=
  let heartbeats := maxHeartbeats.get opts
  let opts := Meta.synthInstance.maxHeartbeats.set opts 0
  if heartbeats == 0 then opts else maxHeartbeats.set opts (max heartbeats 4000000)

/-- `#harness_gen_spec_limits #gen_spec`: `#gen_spec` under `genSpecLimits`,
which the commands after it do not keep. (Not `set_option … in`: that runs the
command in a scope of its own, and Veil's module state, a scoped environment
extension, would not outlive it.) -/
syntax (name := harnessGenSpecLimits) "#harness_gen_spec_limits " command : command

@[command_elab harnessGenSpecLimits]
def elabHarnessGenSpecLimits : CommandElab := fun stx => do
  let opts := (← getScope).opts
  -- Veil captures options when it registers the native dischargers, and starts
  -- doesNotThrow here. Later hand proofs elaborate in the enclosing scope.
  let limits := veil.smt.finiteModelFind.set (genSpecLimits opts) true
  let limits := if InVeil.harness.goalStatementsOnly.get opts then veil.deferVCGeneration.set limits true else limits
  modifyScope fun scope => { scope with opts := limits }
  try elabCommand stx[1]
  finally modifyScope fun scope => { scope with opts := opts }

/-- Export current statements for just the requested goals. The same builders
as verification produce the statements, including their instantiation. -/
elab "#harness_goal_statements " path:str requests:str : command => do
  unless InVeil.harness.goalStatementsOnly.get (← getOptions) do
    throwError "goal statements require export mode"
  let mod ← getCurrentModule
  mod.throwIfSpecNotFinalized
  mod.generateDeferredWPs
  let pairs ← liftIO <| IO.ofExcept do
    fromJson? (α := Array (String × String)) (← Json.parse requests.getString)
  let derivations := (InVeil.derivationsExt.getState (← getEnv)).filter (·.veilModule == mod.name)
  let rows ← pairs.mapM fun (actText, propText) => do
    let act := actText.toName
    let prop := propText.toName
    let data ← if act == InVeil.deriveAction then do
      let some d := derivations.find? (·.target == prop)
        | throwError "no derivation goal for {prop}"
      mod.proofInstantiateVC (← InVeil.implicationVC mod d)
    else do
      let some a := (InVeil.actsToCheck mod).find? (·.name == act)
        | throwError "unknown action {act}"
      let style := if prop == `doesNotThrow then .wp else InVeil.primaryStyle a
      mod.mkInvariantGoalVC (mkIdent act) (mkIdent prop) style
    discard <| liftTermElabM data.toVCStatement.type
    let vc : VerificationCondition VCMetadata SmtResult := { data with uid := 0, dischargers := #[] }
    let text ← liftCoreM (inductionTheoremText vc)
    return Json.arr #[toJson actText, toJson propText, toJson text]
  liftIO <| IO.FS.writeFile path.getString (Json.arr rows).compress

/-- The declarations `veil_apply_local_wp` resolves, that `#gen_spec` may
have failed to make. -/
def localVCDeclarations : List Name :=
  [toCoreSimplifiedEqName assembledInvariantsName, toCoreSimplifiedEqName assembledAssumptionsName,
   localMeetsSpecificationIfSuccessfulAssumingName]

/-- Fails, naming the cause, when the action goals of `mod` cannot take their
local form (see above): `what` (the check, `#inveil_gen_theorems`) would end
every one in an error. -/
def requireLocalVCs (mod : Veil.Module) (what : String) : CommandElabM Unit := do
  mod.throwIfSpecNotFinalized
  unless mod._useLocalRPropTC && !mod.invariants.isEmpty do return
  let missing ← liftTermElabM <| localVCDeclarations.filterM fun name => do
    try discard <| resolveGlobalConstNoOverloadCore name; return false
    catch _ => return true
  unless missing.isEmpty do
    throwError m!"{what} was not run: #gen_spec could not build the local form of the action goals \
      ({missing} missing; its warning `unable to …` says why). Every action goal would end in an error \
      (`cannot translate Type`). The usual cause is a heartbeat limit on the invariant conjunction: \
      #gen_spec runs with no `synthInstance.maxHeartbeats` limit and with `maxHeartbeats` at least \
      4000000; for more, put `set_option maxHeartbeats <n>` on a line of its own before #gen_spec \
      (`set_option … in #gen_spec` loses what #gen_spec builds)."

/-- `#harness_local_vcs <check>`: the check command, unless the module's
action goals cannot take their local form (`requireLocalVCs`): then an error,
and no goal is started. -/
syntax (name := harnessLocalVCs) "#harness_local_vcs " command : command

@[command_elab harnessLocalVCs]
def elabHarnessLocalVCs : CommandElab := fun stx => do
  unless InVeil.harness.goalStatementsOnly.get (← getOptions) do
    requireLocalVCs (← getCurrentModule) "the check"
  elabCommand stx[1]

/- ## Attempts from some of the clauses

A goal assumes the whole invariant, and with many clauses the solver can time
out where a few would do. So `#harness_check` can attempt a goal from some of
its clauses first: each of the goal's rungs (`HarnessRung`) is a pair of
attempts, without and then with finite model finding, from the rung's clauses
(all of them without `premises`) under the rung's solver limit (the run's
without `timeout`), and the goal's rungs, in order, are all its attempts.

An attempt from some of the clauses runs Veil's local WP path as the goal's own
attempt does (`veil_apply_local_wp`, then `__veil_solve_wplo`), with one step
between the two: `harness_keep_clauses` keeps, of the invariant hypothesis
`hinv`, the conjuncts of the rung's clauses. Each kept conjunct is found by being
its clause (`<clause>.core_simplified`, the clause made as Veil makes the
invariant's conjunction, `Module.simplifyLocalRPropCore`), never taken by its
position alone (`harnessLocate`). A goal that has no local WP form, or whose invariant does not
split into its clauses, fails such an attempt, and its next rung goes on. A rung may likewise keep
only some of the model's assumptions (`harness_keep_assumptions`, on the assumptions hypothesis
`has`): heavy assumptions can swamp the solver on a goal that needs none of them.

A model such an attempt finds is a model of fewer clauses (or assumptions) than the invariant:
never a counterexample to induction. Its result is published as `unknown`
(`PREMISES_INSUFFICIENT`), through a channel of its own (`premisesProxy`).
For a rung that asks for it (`showModel`: the premises an agent picked), the
model is kept on the side, never in the result, and the progress file gives
it apart, by attempt (`premises_models`): it shows what the picked clauses
leave out. -/

/-- One rung of a goal's attempts: its dischargers' name part (`_<tag>`, none
when empty), the clauses its invariant keeps (all when none), the model's
assumptions it keeps (all when none, `harness_keep_assumptions`), its solver
limit in seconds (the run's when none), its resource limit per solver query
(`veil.smt.rlimit`, the run's when none, none when 0), its one finite-model-find
setting (the run's, `harness.fmf`, when none), and whether a model its attempts
find is kept (`premises_models`). -/
structure HarnessRung where
  tag : String
  premises : Option (Array Name) := none
  assumptions : Option (Array Name) := none
  timeout : Option Nat := none
  /-- An optional whole-attempt wall guard with a separate allowance for Lean work. -/
  attemptTimeout : Option Nat := none
  rlimit : Option Nat := none
  fmf : Option Bool := none
  showModel : Bool := false
  /-- Veil's frame proof (`veil_frame`) on this rung: `auto`, before its solver
  attempts when its clauses include the goal's own (the one clause a frame proof
  uses); `only`, it alone (an entry the frame proof decided, replayed); `off`, never
  (an entry a solver attempt decided, replayed). -/
  frame : String := "auto"
  smgmt : Bool := false

/-- `e` split into `n` conjuncts along its right spine: the first `n - 1` left
children and the rest. A clause that is itself a conjunction stays whole. -/
def harnessSpine (e : Expr) (n : Nat) : Option (Array Expr) := Id.run do
  let mut parts := #[]
  let mut e := e
  for _ in [0:n - 1] do
    match e.consumeMData.and? with
    | some (a, b) => parts := parts.push a; e := b
    | none => return none
  return some (parts.push e)

/-- Each of `parts` (the right spine of `h`'s type) with its proof, a projection of `h`. -/
def harnessProjections (h : Expr) (parts : Array Expr) : Array (Expr × Expr) := Id.run do
  let mut proofs := #[]
  let mut e := h
  -- The conjunction of the parts from each position on, built once from the right.
  let mut rests : Array Expr := #[]
  let mut rest := parts.back!
  for i in [0:parts.size - 1] do
    rests := rests.push rest
    rest := mkAnd parts[parts.size - 2 - i]! rest
  for i in [0:parts.size] do
    if i + 1 < parts.size then
      let after := rests[parts.size - 2 - i]!
      proofs := proofs.push (parts[i]!, mkApp3 (mkConst ``And.left) parts[i]! after e)
      e := mkApp3 (mkConst ``And.right) parts[i]! after e
    else
      proofs := proofs.push (parts[i]!, e)
  return proofs

/-- The hypothesis of clause `clause` in an attempt (`hinv_<clause>`). -/
def harnessClauseHyp (clause : Name) : Name :=
  Name.mkSimple ("hinv_" ++ "_".intercalate (clause.components.map toString))

open Meta in
/-- The value `prove_on_instantiation` gives the module's parameter `n`, in the
goal's context (it names only parameters the goal has), if it gives one. A
parameter SMT sees is not a local of the goal: its value is in its place. -/
def harnessInstantiated? (n : Name) (dom : Expr) : MetaM (Option Expr) := do
  let some mod := (← Veil.localEnv.get).currentModule | return none
  let some e := mod._proofInstantiation.bind (·.find? n) | return none
  Term.TermElabM.run' do
    let v ← Term.elabTermEnsuringType e.replacement dom
    Term.synthesizeSyntheticMVarsNoPostponing
    return some (← instantiateMVars v)

open Meta in
/-- `fn` applied to the goal's own arguments: each binder by its name (a field
`f` as `th.f` or `st.f`, the names `veil_apply_local_wp` gives the fields), an
instance binder by synthesis, a parameter the goal has as a value by that value
(`harnessInstantiated?`). -/
def harnessApplyToGoal (fn : Expr) : MetaM Expr := do
  let mut ty ← inferType fn
  let mut args := #[]
  repeat
    let .forallE n dom body bi := ty | break
    let arg ← if bi.isInstImplicit then synthInstance dom else
      let n := n.eraseMacroScopes
      match [n, `th ++ n, `st ++ n].findSome? ((← getLCtx).findFromUserName? ·) with
      | some found => pure found.toExpr
      | none => match ← harnessInstantiated? n dom with
        | some v => pure v
        | none => throwError "harness_keep_clauses: the goal has no local {n}"
    args := args.push arg
    ty := body.instantiate1 arg
  return mkAppN fn args

open Meta in
/-- The conjunct of each of `names` (clauses of module `mod`, in the module's order) in `h : whole`,
the invariant hypothesis after `veil_apply_local_wp`, with its proof from `h`: found by what the
clause says (`<clause>.core_simplified`, as Veil makes the invariant's conjunction), from where the
clause before it was found, never by its position alone. A clause that is `True` has no conjunct
(Veil's simplification leaves it out of the invariant) and is not in the result; the last clause may
be the rest of the conjunction (a clause that is itself a conjunction). An error says which clause
has no conjunct. The same for the model's assumptions in the assumptions hypothesis `has`
(`what` names which), whose conjunction Veil makes the same way (`Module.simplifyLocalTheoryPropCore`). -/
def harnessLocate (mod : Name) (h whole : Expr) (names : Array Name) (what : String := "clause") :
    MetaM (Except MessageData (Array (Name × Expr × Expr))) := do
  -- Each position of the right spine: its conjunct and the rest from it on, with their proofs.
  let mut spine : Array (Expr × Expr × Expr × Expr) := #[]
  let mut rest := whole
  let mut proof := h
  repeat
    match rest.consumeMData.and? with
    | some (a, b) =>
      spine := spine.push (a, mkApp3 (mkConst ``And.left) a b proof, rest, proof)
      proof := mkApp3 (mkConst ``And.right) a b proof
      rest := b
    | none => spine := spine.push (rest, proof, rest, proof); break
  let mut found := #[]
  let mut cursor := 0
  for name in names do
    let core := mod ++ name ++ `core_simplified
    unless (← getEnv).contains core do
      return .error m!"{what} {name} has no simplified core (`harnessClauseCores`)"
    let some expected ← unfoldDefinition? (← harnessApplyToGoal (← mkConstWithLevelParams core))
      | return .error m!"cannot unfold {core}"
    let expected := expected.headBeta
    if expected.isConstOf ``True then continue
    let mut hit := none
    for i in [cursor:spine.size] do
      let (part, partProof, tail, tailProof) := spine[i]!
      if ← withReducible (isDefEq expected part) then hit := some (i + 1, part, partProof); break
      if ← withReducible (isDefEq expected tail) then hit := some (spine.size, tail, tailProof); break
    match hit with
    | some (next, part, partProof) => found := found.push (name, part, partProof); cursor := next
    | none =>
      let whose := if what == "clause" then "the invariant" else "the assumptions"
      return .error m!"no conjunct of {whose} is {what} {name}:{indentExpr expected}"
  return .ok found

/- ## A clause the solver cannot take costs only itself

Veil leaves out of a query the hypotheses the solver's translation cannot take
(`translatableHints`: `HINTS_DROPPED`), each whole. The invariant is one
hypothesis, `hinv`: one clause that does not translate (a comparison of
functions, a cardinality) and it is left out whole, so a goal that needs any
other clause stays undecided.

So an attempt of the harness sets such clauses aside: each becomes a
hypothesis of its own, `hinv_<clause>`, and `hinv` keeps the others. Veil then
leaves out only those, and the reason names them. Whether a clause translates
is tried once in a run (`translates`), on the first goal that has it, as
Veil tries a hint (lean-smt's preprocessing and translation, no solver): a
module whose clauses all translate pays nothing more for a goal, and its
queries are what they were.

Nothing is rewritten: `veil_apply_local_wp` leaves `hinv` as
`Invariants.core_simplified`, unfolded, the conjunction of the clauses'
simplified cores, and each hypothesis is a projection of it, built as a term. -/

/-- Whether the solver's translation takes each clause seen so far, by module and clause. -/
initialize translates : IO.Ref (Std.HashMap (Name × Name) Bool) ← IO.mkRef {}

open Meta in
/-- Whether Veil keeps the hints `hs` in a query: lean-smt's preprocessing and
translation, against `False`, and cvc5's parse of the result (Veil's
`smtTranslates`, as its preflight tries each hint, without the solver). Throws
when not: a hint that translates but does not parse is dropped by Veil whole,
so a clause that does not parse must be set aside on its own too. -/
def harnessTranslateHints (g₀ : MVarId) (hs : Array Expr) : MetaM Unit := do
  let embedBool := !veil.smt.trust.get (← getOptions)
  unless ← Veil.smtTranslates g₀ hs embedBool (withGoal := false) do
    throwError "the hints do not translate or do not parse"

open Meta in
/-- Whether lean-smt translates a query with the hint `h` (as Veil's `smtTranslates`,
against `False`), judged as the attempt's query judges it. Nothing it does is kept.

The query takes `h` after `veil_fol !` (in `__veil_solve_wplo`) has unpacked each
structure in the context, a class instance among them (`lq : TSeq …`, an enum's
`role_Enum`), into its fields, and `veil_dsimp +instances` has reduced the operations
on it (`TSeq.len lq` to the function `lq.len`): an instance itself does not translate
("cannot translate Type"). So a clause that does not translate as it is, but mentions
such a structure, is tried again after the same two steps, on a goal of its own; one
that translates as it is, or mentions no structure, is judged exactly as before. -/
def harnessTranslates (g : MVarId) (h : Expr) : MetaM Bool :=
  withoutModifyingState <| g.withContext do
    let fvars := ((← (Expr.collectFVars h).run {}).snd).fvarIds
    let fresh : MetaM MVarId := do (← mkFreshExprMVar (mkConst ``False)).mvarId!.cleanup fvars
    try
      harnessTranslateHints (← fresh) #[h]
      return true
    catch _ => pure ()
    let env ← getEnv
    let unpacked ← fvars.anyM fun fv => do
      let some n := (← instantiateMVars (← fv.getType)).getAppFn'.constName? | return false
      return n != ``And && isStructure env n
    unless unpacked do return false
    try
      let hint := `__harness_hint
      let (_, g₀) ← (← (← fresh).assert hint (← inferType h) h).intro1P
      let gs ← Term.TermElabM.run' do
        Tactic.run g₀ do
          Tactic.evalTactic (← `(tactic| (veil_destruct'; try veil_dsimp +$(mkIdent `instances) only at *)))
      let [g₁] := gs | return false
      g₁.withContext do
        let some d := (← getLCtx).findFromUserName? hint | throwError "the hint is gone"
        harnessTranslateHints g₁ #[d.toExpr]
      return true
    catch _ => return false

open Meta in
/-- `g` with `hyps` in place of the hypothesis `h`, where `h` was in the local context: so that
the context an attempt from some of the clauses ends with is, but for what it drops, the one
an attempt from all of them has (`harness_renumber`). -/
def harnessReplaceHyp (g : MVarId) (h : FVarId) (hyps : Array Hypothesis) : MetaM MVarId := do
  let mut g := g
  for hyp in hyps.reverse do
    g := (← g.assertAfter h hyp.userName hyp.type hyp.value).mvarId
  g.clear h

open Meta in
/-- The goal `g` with its invariant hypothesis `hinv` made of `parts` (each clause of
module `mod` it has: its name, its conjunct, the conjunct's proof from `hinv`):
the clauses the solver's translation does not take each a hypothesis
`hinv_<clause>`, and `hinv` the conjunction of the others. With none set aside,
and `hinv` already exactly `parts`, `g` itself. -/
def harnessSetAside (g : MVarId) (hinv : FVarId) (mod : Name) (parts : Array (Name × Expr × Expr))
    (whole : Bool := false) : MetaM MVarId := g.withContext do
  let mut aside := #[]
  let mut rest := #[]
  for (name, part, proof) in parts do
    let known := (← translates.get)[(mod, name)]?
    let ok ← match known with
      | some ok => pure ok
      | none =>
        let ok ← harnessTranslates g proof
        translates.modify (·.insert (mod, name) ok)
        pure ok
    if ok then rest := rest.push (part, proof)
    else aside := aside.push { userName := harnessClauseHyp name, «type» := part, value := proof : Hypothesis }
  if whole && aside.isEmpty then return g
  let mut hyps := aside
  unless rest.isEmpty do
    let proof ← rest.pop.foldrM (init := rest.back!.2) fun (p, pf) after => do
      return mkApp4 (mkConst ``And.intro) p (← inferType after) pf after
    hyps := hyps.push { userName := `hinv, «type» := mkAndN (rest.map (·.1)).toList, value := proof }
  harnessReplaceHyp g hinv hyps

syntax (name := harnessKeepClauses) "harness_keep_clauses" " [" ident,* "]" : tactic

open Lean Elab Tactic Meta in
@[tactic harnessKeepClauses]
def elabHarnessKeepClauses : Tactic := fun stx => do
  let kept := (stx[2].getSepArgs).map (·.getId)
  -- The local form may leave nothing to prove (a clause that is `True`): then, as Veil's steps, nothing is done.
  if (← getUnsolvedGoals).isEmpty then return
  let mod ← getCurrentModule (errMsg := m!"harness_keep_clauses runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  for name in kept do
    unless clauses.contains name do
      throwError "harness_keep_clauses: no clause {name}; the clauses are {clauses.toList}"
  liftMetaTactic fun g => g.withContext do
    let some decl := (← getLCtx).findFromUserName? `hinv
      | throwError "harness_keep_clauses: the goal has no invariant hypothesis `hinv`"
    match ← harnessLocate mod.name decl.toExpr (← instantiateMVars decl.type) (clauses.filter kept.contains) with
    | .error problem => throwError "harness_keep_clauses: {problem}"
    | .ok chosen => return [← harnessSetAside g decl.fvarId mod.name chosen]

/-- `harness_keep_assumptions [a₁, …]`, after `veil_apply_local_wp`: of the
assumptions hypothesis `has` (the model's assumptions, `Assumptions.core_simplified`
unfolded), only the conjuncts of the assumptions named, found as
`harness_keep_clauses` finds clauses (`harnessLocate`); `has` the conjunction of
those, and gone when none is kept. Dropping a hypothesis only makes the goal
stronger, so a goal proven so holds with every assumption. -/
syntax (name := harnessKeepAssumptions) "harness_keep_assumptions" " [" ident,* "]" : tactic

open Lean Elab Tactic Meta in
@[tactic harnessKeepAssumptions]
def elabHarnessKeepAssumptions : Tactic := fun stx => do
  let kept := (stx[2].getSepArgs).map (·.getId)
  if (← getUnsolvedGoals).isEmpty then return
  let mod ← getCurrentModule (errMsg := m!"harness_keep_assumptions runs inside a Veil module")
  let assumptions := mod.assumptions.map (·.name)
  for name in kept do
    unless assumptions.contains name do
      throwError "harness_keep_assumptions: no assumption {name}; the assumptions are {assumptions.toList}"
  liftMetaTactic fun g => g.withContext do
    -- A model without assumptions has none to drop (`has` is then `True`, or absent).
    if assumptions.isEmpty then return [g]
    let some decl := (← getLCtx).findFromUserName? `has
      | throwError "harness_keep_assumptions: the goal has no assumptions hypothesis `has`"
    match ← harnessLocate mod.name decl.toExpr (← instantiateMVars decl.type) (assumptions.filter kept.contains)
        (what := "assumption") with
    | .error problem => throwError "harness_keep_assumptions: {problem}"
    | .ok chosen =>
      if chosen.isEmpty then return [← g.clear decl.fvarId]
      let parts := chosen.map fun (_, part, proof) => (part, proof)
      let proof ← parts.pop.foldrM (init := parts.back!.2) fun (p, pf) after => do
        return mkApp4 (mkConst ``And.intro) p (← inferType after) pf after
      return [← harnessReplaceHyp g decl.fvarId
        #[{ userName := `has, «type» := mkAndN (parts.map (·.1)).toList, value := proof }]]

/-- `hinv` with the clauses the solver's translation cannot take set aside
(`harnessSetAside`), after `veil_apply_local_wp`: for an attempt from every
clause. A goal without `hinv` (the initializer's), or whose invariant's
conjuncts are not found to be the module's clauses, is left as it is. -/
syntax (name := harnessSplitClauses) "harness_split_clauses" : tactic

open Lean Elab Tactic Meta in
@[tactic harnessSplitClauses]
def elabHarnessSplitClauses : Tactic := fun _ => do
  -- The local form may leave nothing to prove (a clause that is `True`): then, as Veil's steps, nothing is done.
  if (← getUnsolvedGoals).isEmpty then return
  let mod ← getCurrentModule (errMsg := m!"harness_split_clauses runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  liftMetaTactic fun g => g.withContext do
    let some decl := (← getLCtx).findFromUserName? `hinv | return [g]
    let whole ← instantiateMVars decl.type
    match harnessSpine whole clauses.size with
    | some parts =>
      let parts := (harnessProjections decl.toExpr parts).zip clauses
      return [← harnessSetAside g decl.fvarId mod.name (parts.map fun ((part, proof), name) => (name, part, proof))
        (whole := true)]
    | none =>
      -- Fewer conjuncts than clauses (a clause that is `True` is not in the invariant): each clause's
      -- conjunct by what it says, when `#harness_check` made the clauses' cores (`harnessCoresIfShort`).
      let env ← getEnv
      unless clauses.all fun c => env.contains (mod.name ++ c ++ `core_simplified) do return [g]
      match ← harnessLocate mod.name decl.toExpr whole clauses with
      | .error _ => return [g]
      | .ok parts => return [← harnessSetAside g decl.fvarId mod.name parts (whole := true)]

/-- The assertion cores expose field reads already. The action's WP can still apply a ghost
function to assembled theory and state records. Veil's `nextSimp` unfolds ghost relations.
Unfold ghost functions and reduce their canonical field projections before SMT translation.
The interactive tactic can also normalize hypotheses. -/
elab "harness_normalize_ghost_reads" : tactic => Lean.Elab.Tactic.withMainContext do
  let mod ← getCurrentModule
  let ghosts := InVeil.ghostFunctions mod
  unless ghosts.isEmpty do
    let used := (← Lean.Elab.Tactic.getMainTarget).getUsedConstants
    if ghosts.any used.contains then
      let ids := ghosts.map mkIdent
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        veil_dsimp +$(mkIdent `instances) only
          [$[$ids:ident],*, $(mkIdent ``FieldRepresentation.get):ident, $(mkIdent ``id):ident]))

macro "harness_solve_wplo" : tactic =>
  `(tactic| (harness_normalize_ghost_reads; __veil_solve_wplo))

elab_rules : tactic | `(tactic| harness_solve_wp) => do
  let saved ← Lean.Elab.Tactic.saveState
  let localForm ← try
      Lean.Elab.Tactic.evalTactic (← `(tactic| veil_apply_local_wp)); pure true
    catch _ => saved.restore; pure false
  if localForm then
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (harness_split_clauses; set_option harness.renumberSmtLocals true in harness_solve_wplo)))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| (veil_intros; __veil_solve_wp_conservative)))


/-- A channel to the VC manager that publishes a model as `unknown`
(`PREMISES_INSUFFICIENT`): for the attempts from some of the clauses. With
`kept`, the model is first added there, by the attempt's name. -/
def premisesProxy (kept : Option (IO.Ref (Array (String × Json))) := none) :
    BaseIO (Std.Channel (ManagerNotification VCMetadata SmtResult)) := do
  let proxy ← Std.Channel.new
  let _ ← proxy.forAsync fun n => do
    if let some ref := kept then
      if let ManagerNotification.dischargerResult id (.disproven (some model) _) := n then
        ref.modify (·.push (id.name.toString, toJson model))
    let n := match n with
      | .dischargerResult id (.disproven _ time) =>
        .dischargerResult id (.unknown (some (.unknown #["PREMISES_INSUFFICIENT"])) time)
      | n => n
    discard <| vcManagerCh.send n
  return proxy

/-- The simplified local core of each of `names` (`<clause>.core_simplified`), as Veil makes the
invariant's (`Module.simplifyLocalRPropCore`): what `harness_keep_clauses` checks each kept conjunct
against. A declaration, so made once, by a command, for every attempt. -/
def harnessClauseCores (mod : Veil.Module) (names : Array Name) : CommandElabM Unit :=
  liftTermElabM do
    for c in names do
      unless (← getEnv).contains (mod.name ++ c ++ `core_simplified) do
        mod.simplifyLocalRPropCore c

/-- The simplified local core of each of `names`, assumptions of `mod`
(`<assumption>.core_simplified`), as Veil makes the assumptions' conjunction
(`Module.simplifyLocalTheoryPropCore`): what `harness_keep_assumptions` checks each kept conjunct
against. -/
def harnessAssumptionCores (mod : Veil.Module) (names : Array Name) : TermElabM Unit := do
  for a in names do
    unless (← getEnv).contains (mod.name ++ a ++ `core_simplified) do
      mod.simplifyLocalTheoryPropCore a

/-- The cores of every clause, when the invariant has fewer conjuncts than the module has clauses
(`Invariants.core_simplified`: Veil's simplification leaves a clause that is `True` out): what
`harness_split_clauses` then finds each clause's conjunct by. Nothing otherwise. -/
def harnessCoresIfShort (mod : Veil.Module) : CommandElabM Unit := do
  let clauses := mod.invariants.map (·.name)
  let some info := (← getEnv).find? (mod.name ++ `Invariants ++ `core_simplified) | return
  let some value := info.value? | return
  let rec body (e : Expr) : Expr := match e with | .lam _ _ b _ => body b | e => e
  if (harnessSpine (body value) clauses.size).isNone then harnessClauseCores mod clauses

/-- `#harness_clause_cores`: `harnessClauseCores` for every clause of the module. -/
elab "#harness_clause_cores" : command => do
  let mod ← getCurrentModule
  harnessClauseCores mod (mod.invariants.map (·.name))

/-- The finite-model-find settings of each goal's attempts (`harness.fmf`). -/
def fmfSettings : CommandElabM (List Bool) := do
  match harness.fmf.get (← getOptions) with
  | "portfolio" => pure [false, true]
  | "off" => pure [false]
  | "on" => pure [true]
  | other => throwError "harness.fmf is \"portfolio\", \"off\" or \"on\", not {repr other}"

/-- Each goal with rungs (by action and property) made over to them, before
any of its dischargers starts; the wall limits of the attempts that have
their own, by discharger name, for `enforceTimeLimit`. A rung naming no clause
of the module is refused. The models of rungs that keep them go to `models`. -/
def harnessRungs (mod : Veil.Module) (rungs : Std.HashMap (String × String) (Array HarnessRung))
    (models : IO.Ref (Array (String × Json))) : CommandElabM (Std.HashMap Name Nat) := do
  if rungs.isEmpty then return {}
  let scale := InVeil.replayTime (← getOptions)
  let clauses := mod.invariants.map (·.name)
  let assumptions := mod.assumptions.map (·.name)
  let mut kept : Std.HashSet Name := {}
  let mut keptAssumptions : Std.HashSet Name := {}
  for (_, rs) in rungs.toArray do
    for r in rs do
      unless r.tag.all Char.isAlphanum do
        throwError "#harness_check: a rung's tag is letters and digits, not {repr r.tag}"
      for c in r.premises.getD #[] do
        unless clauses.contains c do
          throwError "#harness_check: rung {r.tag} names no clause {c}; the clauses are {clauses.toList}"
        kept := kept.insert c
      for a in r.assumptions.getD #[] do
        unless assumptions.contains a do
          throwError "#harness_check: rung {r.tag} names no assumption {a}; the assumptions are {assumptions.toList}"
        keptAssumptions := keptAssumptions.insert a
  harnessClauseCores mod kept.toArray
  liftTermElabM <| harnessAssumptionCores mod keptAssumptions.toArray
  let proxy ← premisesProxy
  let showing ← premisesProxy (some models)
  let settings ← fmfSettings
  Verifier.withVCManager fun ref => do
    let mut mgr ← ref.get
    let proved ← handProved mgr
    let mut limits : Std.HashMap Name Nat := {}
    for (vcId, vc) in mgr.nodes.toArray do
      let .induction i := vc.metadata | continue
      let some rs := rungs[(nameKey i.action, nameKey i.property)]? | continue
      if vc.dischargers.isEmpty || vc.dischargers.any (·.isInteractive) || proved.contains vcId then continue
      if InVeil.isDerivedVC vc then continue
      unless vc.dischargers.all (fun d => mgr.dischargerStatus vc d matches .notStarted) do continue
      let some (frame, terms) := harnessTerms vc | continue
      -- A derivation's goal has no invariant hypothesis to cut down: its premises are some of its sources.
      let isDerive := i.action == InVeil.deriveAction
      if isDerive && rs.any (fun r => r.assumptions.isSome) then
        throwError "#harness_check: the derivation goal derive/{i.property} takes no assumptions"
      mgr := { mgr with nodes := mgr.nodes.insert vcId { vc with dischargers := #[] } }
      -- The frame proof uses the goal's own clause and no other: before every rung, for the first rung
      -- it may stand for (`HarnessRung.frame`), and named for it.
      let framed (r : HarnessRung) : Bool := match r.frame with
        | "only" => true
        | "off" => false
        | _ => !isDerive && r.premises.all (·.any (nameKey · == nameKey i.property))
      let frame := if frame.isSome && rs.any framed then frame else none
      if let some r := rs.find? framed then
        mgr ← addFrameAttempt mgr vcId frame r.tag
        -- Under the run's solver limit, as any attempt (`enforceTimeLimit`; the final check has no
        -- default limit): one that runs past it is ended `unknown`, inconclusive.
        if frame.isSome then
          if let some d := mgr.nodes[vcId]? >>= (·.dischargers.back?) then
            limits := limits.insert d.id.name (scale (veil.smt.timeout.get (← getOptions)))
      for r in rs do
        -- An entry the frame proof decided is replayed by it alone, and no other configuration is
        -- tried: without a frame proof (Veil made none) its one attempt fails at once, so that the goal
        -- ends unproven and says why.
        if r.frame == "only" then
          if frame.isNone then
            mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm
              (← `(by fail "frame-decided entry: Veil made no frame proof")) i.action
              (nameSuffix := s!"_{r.tag}_FRAME"))
          continue
        for term in terms do
          let attempt ← if isDerive then
              match r.premises with
              | some cs => harnessDeriveTerm term cs
              | none => harnessOwnTerm term
            else match r.premises, r.assumptions with
            | none, none => harnessOwnTerm term
            | some cs, none =>
              `(term| by
                harness_fresh_names; veil_apply_local_wp
                harness_keep_clauses [$(cs.map mkIdent),*]
                set_option harness.renumberSmtLocals true in harness_solve_wplo)
            | some cs, some ks =>
              `(term| by
                harness_fresh_names; veil_apply_local_wp
                harness_keep_assumptions [$(ks.map mkIdent),*]
                harness_keep_clauses [$(cs.map mkIdent),*]
                set_option harness.renumberSmtLocals true in harness_solve_wplo)
            | none, some ks =>
              `(term| by
                harness_fresh_names; veil_apply_local_wp
                harness_keep_assumptions [$(ks.map mkIdent),*]
                harness_split_clauses
                set_option harness.renumberSmtLocals true in harness_solve_wplo)
          -- In place of Veil's solver call (see `replaceVeilSolve`).
          let term ← if isDerive || r.premises.isNone && r.assumptions.isNone then pure attempt
            else pure ((← replaceVeilSolve term attempt true).getD attempt)
          for fmf in (match r.fmf with | some on => [on] | none => settings) do
            let suffix := (if r.tag.isEmpty then "" else "_" ++ r.tag) ++ (if fmf then "_fmf_on" else "_fmf_off")
            let rungOptions (o : Options) : Options :=
              let o := harness.smgmt.set (veil.smt.finiteModelFind.set o fmf) r.smgmt
              let o := match r.rlimit with | some n => veil.smt.rlimit.set o n | none => o
              veil.smt.timeout.set o (scale (r.timeout.getD (veil.smt.timeout.get o)))
            mgr ← withScope (fun sc => { sc with opts := rungOptions sc.opts }) do
              if r.smgmt then
                mgr.addProofDischarger vcId term (suffix.drop 1).toString
              else
                let term ← `(term| by harness_measure_queries (exact $term))
                mgr.mkAddDischarger vcId fun statement id ch =>
                  VCDischarger.fromTerm term i.action statement id (nameSuffix := suffix)
                    -- A model of fewer clauses or fewer assumptions is never a counterexample.
                    (if r.premises.isNone && r.assumptions.isNone then ch else if r.showModel then showing else proxy)
            if let some t := r.attemptTimeout <|> r.timeout then
              if let some d := mgr.nodes[vcId]? >>= (·.dischargers.back?) then
                limits := limits.insert d.id.name (scale t)
    ref.set mgr
    return limits

/- ## Where the check's declarations are, and which goals it runs

`#harness_check` first writes, next to its progress file (`<path>.sources`),
where the module's assertions and procedures are in this file (the range of
the syntax that declared each, `userSyntax`, in UTF-8 bytes), its primary
induction goals (action, property), the SMT solver's limits, and the clauses
whose derivation (`derive`) elaborated, so that their goals are derived ones
(`derivedVCs`; a derivation that failed has none), and each derivation made, with
where it is written (its goal's action is `derive`): what a
caller needs to tell, from the text of exactly what this run elaborated, which
goals an earlier run already decided. Given `selecting <file>`, it then waits
for the caller to write that file, `{"run": [[action, property], ...]}` (or
`{"error": reason}`, which fails the check), and
runs only those goals, and every goal with an interactive proof
(`selectVCs`). -/

/-- The range of `stx` in this file, in UTF-8 bytes; null when it has none. -/
def sourceRange (stx : Syntax) : Json :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop => Json.arr #[toJson start.byteIdx, toJson stop.byteIdx]
  | _, _ => Json.null

/-- How the check runs the solver, beyond what each goal's attempt records (its
premises, its finite-model-find setting and its limits, `smt_timeout` and
`smt_rlimit` or its rung's):
the margin an attempt may run past its limit (`enforceTimeLimit`: a limit bounds
each attempt, ended at the limit and the margin, and each solver query in it,
`veil.smt.timeout`), and every option of Veil's SMT path, the solver or the
harness set where the check runs, as set. -/
def solverReport (opts : Options) : Json := Id.run do
  let mut shown : List (String × Json) := []
  for (name, value) in opts do
    let text := name.toString
    unless text.startsWith "veil.smt." || text.startsWith "smt." || text.startsWith "harness." do continue
    if [`veil.smt.timeout, `veil.smt.rlimit, `veil.smt.finiteModelFind, `harness.fmf].contains name then continue
    shown := (text, match value with
      | .ofString v => toJson v | .ofBool v => toJson v | .ofNat v => toJson v
      | .ofInt v => toJson v | .ofName v => toJson v.toString | .ofSyntax v => toJson (toString v)) :: shown
  return Json.mkObj [("time_limit_margin", toJson (harness.timeLimitMargin.get opts)),
    ("options", Json.mkObj shown.reverse)]

/-- What `<path>.sources` holds (see above). -/
def harnessSources (mod : Veil.Module) (mgr : VCManager VCMetadata SmtResult) : CommandElabM Json := do
  let assertions := mod.assertions.map fun a =>
    Json.mkObj [("name", toJson a.name), ("kind", toJson (toString a.kind)), ("range", sourceRange a.userSyntax)]
  let procedures := mod.procedures.map fun p =>
    let kind := match p.info with
      | .initializer => "initializer"
      | .action _ _ => "action"
      | .procedure _ => "procedure"
    Json.mkObj [("name", toJson p.name), ("kind", toJson kind), ("range", sourceRange p.userSyntax)]
  let vcs := (primaryInductionVCs mgr).map fun (_, i) => Json.arr #[toJson i.action, toJson i.property]
  let mut derived : Array Name := #[]
  for d in ← InVeil.derivedVCs.get do
    if d.managerId == mgr._managerId && !derived.contains d.target then derived := derived.push d.target
  -- The actions whose primary VCs are in the transition form (`InVeil.primaryStyle`), the rest in wp.
  let transitions := (InVeil.actsToCheck mod).filterMap fun p =>
    if InVeil.primaryStyle p matches .tr then some (toJson p.name) else none
  -- Each derivation made (`derive`): its derived clause, its sources and where it is written.
  let derivations := (← InVeil.madeDerivations.get).filter (·.managerId == mgr._managerId) |>.map fun d =>
    Json.mkObj [("name", toJson d.target), ("sources", toJson d.sources), ("range", sourceRange d.ref)]
  return Json.mkObj [("assertions", toJson assertions), ("procedures", toJson procedures),
    ("vcs", toJson vcs), ("derived", toJson derived), ("derivations", toJson derivations),
    ("transitions", toJson transitions), ("smt_timeout", toJson (veil.smt.timeout.get (← getOptions))),
    ("smt_rlimit", toJson (veil.smt.rlimit.get (← getOptions))),
    ("solver", solverReport (← getOptions)),
    ("source_bytes", toJson (← getFileMap).source.utf8ByteSize)]

/-- The goals the caller selected, read from `file` once it exists (it is
written whole, by a rename), within `seconds`, and the rungs of those that
have their own (`HarnessRung`: `"rungs": {"<action>\u0000<property>": [{"tag",
"premises", "assumptions", "timeout", "attempt_timeout", "rlimit", "fmf", "frame"}, …]}`,
`attempt_timeout` overrides the harness's whole-attempt limit. A missing or null
`premises`, `assumptions`, `timeout`, `rlimit` or `fmf` being every clause, every
assumption, the run's limits or the run's settings; `fmf` is `"off"` or `"on"`;
`frame` is `"auto"` (when missing), `"only"` or `"off"`). -/
def awaitSelection (file : String) (seconds : Nat := 600) :
    IO (Std.HashSet (String × String) × Std.HashMap (String × String) (Array HarnessRung)) := do
  let deadline := (← IO.monoMsNow) + seconds * 1000
  repeat
    if ← System.FilePath.pathExists file then break
    if (← IO.monoMsNow) > deadline then
      throw <| IO.userError s!"#harness_check: no goal selection in {file} within {seconds} s"
    IO.sleep 20
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  if let .ok (message : String) := json.getObjValAs? String "error" then
    throw <| IO.userError s!"#harness_check: the goal selection failed: {message}"
  let pairs ← IO.ofExcept (json.getObjValAs? (Array (String × String)) "run")
  let mut rungs := {}
  if let .ok (.obj entries) := json.getObjVal? "rungs" then
    for (key, value) in entries.toArray do
      let [act, prop] := key.splitOn "\u0000"
        | throw <| IO.userError s!"#harness_check: a rung key is \"<action>\\u0000<property>\", not {repr key}"
      let items ← IO.ofExcept (value.getArr?)
      let parsed ← items.mapM fun item => IO.ofExcept do
        let tag ← item.getObjValAs? String "tag"
        let premises ← match item.getObjVal? "premises" with
          | .ok .null | .error _ => pure none
          | .ok names => some <$> (fromJson? names : Except String (Array String))
        let assumptions ← match item.getObjVal? "assumptions" with
          | .ok .null | .error _ => pure none
          | .ok names => some <$> (fromJson? names : Except String (Array String))
        let timeout ← match item.getObjVal? "timeout" with
          | .ok .null | .error _ => pure none
          | .ok n => some <$> (fromJson? n : Except String Nat)
        let attemptTimeout ← match item.getObjVal? "attempt_timeout" with
          | .ok .null | .error _ => pure none
          | .ok n => some <$> (fromJson? n : Except String Nat)
        let rlimit ← match item.getObjVal? "rlimit" with
          | .ok .null | .error _ => pure none
          | .ok n => some <$> (fromJson? n : Except String Nat)
        let fmf ← match item.getObjVal? "fmf" with
          | .ok .null | .error _ => pure none
          | .ok (.str "off") => pure (some false)
          | .ok (.str "on") => pure (some true)
          | .ok other => throw s!"a rung's fmf is \"off\" or \"on\", not {other.compress}"
        let showModel := (item.getObjValAs? Bool "show_model").toOption.getD false
        let frame ← match item.getObjVal? "frame" with
          | .ok .null | .error _ => pure "auto"
          | .ok (.str "auto") => pure "auto"
          | .ok (.str "only") => pure "only"
          | .ok (.str "off") => pure "off"
          | .ok other => throw s!"a rung's frame is \"auto\", \"only\" or \"off\", not {other.compress}"
        let smgmt ← match item.getObjVal? "backend" with
          | .error _ => pure false
          | .ok (.str "smgmt") => pure true
          | .ok other => throw s!"unknown rung backend {other.compress}"
        if smgmt && (frame != "off" || fmf != some false || timeout.isNone || rlimit.isNone) then
          throw "a smgmt rung needs an explicit timeout and resource limit, and no frame proof or finite-model finding"
        pure ({ tag, premises := premises.map (·.map String.toName),
                assumptions := assumptions.map (·.map String.toName), timeout, attemptTimeout, rlimit, fmf, showModel,
                frame, smgmt } : HarnessRung)
      rungs := rungs.insert (act, prop) parsed
  return (pairs.foldl (·.insert ·) {}, rungs)

syntax (name := harnessCheck) "#harness_check" str (&"selecting" str)? (ident)? : command

@[command_elab harnessCheck]
def elabHarnessCheck : CommandElab := fun stx => do
  if InVeil.harness.goalStatementsOnly.get (← getOptions) then
    throwError "disable goal statement export mode before checking invariants"
  let path := stx[1].isStrLit?.getD ""
  let mod ← getCurrentModule
  mod.throwIfSpecNotFinalized
  let selection? := if stx[2].isNone then none else stx[2][1].isStrLit?
  let action? := if stx[3].isNone then none else some stx[3][0].getId
  if let some actName := action? then
    if actName == InVeil.deriveAction then
      let managerId := (← Verifier.readVCManager)._managerId
      unless (← InVeil.madeDerivations.get).any (·.managerId == managerId) do
        throwError "No derivation goals are available in this model"
    else
      unless mod.procedures.any (fun p => p.name == actName &&
        match p.info with | .action _ _ => true | _ => false) do
        throwError "Unknown action {actName}"
  -- A derivation's goal (`derive`) with every action's: an action's derived goals stand on it.
  let filter : VCMetadata → Bool := fun m =>
    match m with
    | .induction i => action?.isNone || action? == some i.action || i.action == InVeil.deriveAction
    | _ => false
  let sources ← harnessSources mod (← Verifier.readVCManager)
  liftIO <| IO.FS.writeFile (path ++ ".sources.tmp") sources.compress
  liftIO <| IO.FS.rename (path ++ ".sources.tmp") (path ++ ".sources")
  let mut limits : Std.HashMap Name Nat := {}
  let mut smgmtRungs := false
  let models ← IO.mkRef (#[] : Array (String × Json))
  if let some file := selection? then
    let (selected, rungs) ← liftIO <| awaitSelection file
    smgmtRungs := rungs.toArray.any fun (_, attempts) => attempts.any (·.smgmt)
    Verifier.withVCManager fun ref => do
      let mgr ← primaryOnly (← ref.get)
      ref.set (selectVCs mgr (← handProved mgr) fun act prop => selected.contains (act, prop))
    limits ← harnessRungs mod rungs models
  harnessCoresIfShort mod
  fmfPortfolio
  -- Only a checker-owned process has a supervisor to act on `stalled.json`.
  let recoveryDir := (← IO.getEnv "INVEIL_SOLVER_WORKER_DIR").map System.FilePath.mk
  let restored ← match recoveryDir with
    | none => pure {}
    | some directory => do
      let checkpoint ← liftIO <| readWorkerCheckpoint directory
      models.set checkpoint.models
      restoreWorkerCheckpoint checkpoint
  -- Finish preceding declarations before charging time to proof workers.
  -- Kernel.check on the first batch of frames can otherwise wait for them.
  let _ ← IO.wait (← getEnv).checked
  Verifier.startFiltered filter
  -- A derived clause's VCs get their results from their sources' (`derive`).
  InVeil.startDerivedWatcher
  -- The manager as this command's proof checkpoint sees it, with the shared
  -- automatic results as they advance.
  let readManager ← Verifier.captureVCManager
  let opts ← getOptions
  let (defaultSecs, marginMs) := (veil.smt.timeout.get opts, harness.timeLimitMargin.get opts * 1000)
  let cancelGrace := harness.workerCancelGraceMs.get opts
  let cancelTk ← IO.CancelToken.new
  let cancelled ← IO.mkRef (#[] : Array CancelledAttempt)
  let wrappedTask ← Command.wrapAsyncAsSnapshot (fun () => do
    let mut firstSnapshot := true
    repeat
      let mut mgr ← liftM readManager
      liftIO <| enforceTimeLimit mgr filter limits (some defaultSecs) marginMs fun d elapsed => do
        if recoveryDir.isSome then
          if let some task := d.task then
            let cancelledAt ← IO.monoMsNow
            let awaitedByFrontend := mgr.nodes[d.id.vcId]?.any (Verifier.isDoesNotThrow ·.metadata)
            cancelled.modify (·.push ⟨d.id.name.toString, task, elapsed, cancelledAt, awaitedByFrontend⟩)
      let mut done := harnessDone mgr filter
      if let some directory := recoveryDir then
        let live ← liftIO <| (← cancelled.get).filterM fun attempt => return !(← IO.hasFinished attempt.task)
        liftIO <| cancelled.set live
        unless live.isEmpty do
          -- The dispatcher may already have recorded the TIME_LIMIT published above.
          mgr ← liftM readManager
          done := harnessDone mgr filter
          let now ← IO.monoMsNow
          let stalled := live.filter (fun a => now - a.cancelledAt ≥ cancelGrace)
          -- #gen_spec registers doesNotThrow tasks with Lean's frontend. Its diagnostics
          -- still have to finish even if the manager has already accepted TIME_LIMIT.
          let frontend := done && live.any (·.awaitedByFrontend)
          let blocked := !done && stalled.size ≥ (← getNumCores) && !mgr.readyTasks.isEmpty
          let pressure := !done && !stalled.isEmpty && (← (directory / "memory-pressure").pathExists)
          if blocked || pressure || (frontend && stalled.any (·.awaitedByFrontend)) then
            let reason := if blocked then "stalled_solver_pool" else if pressure then "memory_pressure"
              else "stalled_frontend_task"
            liftIO <| saveWorkerCheckpoint directory mgr restored live (← models.get) reason
            break
          if frontend then done := false
      -- Each goal's text made once, by `goalsAsTheorems`, not by Veil as well.
      let results ← liftCoreM (mgr.toResults filter (includeTheoremText := false))
      let results ← if done || firstSnapshot then liftCoreM (goalsAsTheorems mgr results) else pure results
      let reported ← liftIO <| publishedTimes mgr results
      if firstSnapshot then
        liftIO <| IO.FS.writeFile (path ++ ".goals") (toJson reported).compress
        firstSnapshot := false
      let kept ← liftIO models.get
      let backend := savedAttemptData (toJson reported) restored
      let backend ← if !done then pure backend else do
        let measured ← queryTimes.get
        pure <| backend.setObjVal! "query_times" (Json.mkObj <| measured.toList.filterMap fun (name, times) =>
          if times.isEmpty then none else some (name.toString, toJson times))
      let json := Json.mkObj ([("done", toJson done), ("results", backend)] ++
        if kept.isEmpty then [] else [("premises_models", Json.mkObj kept.toList)])
      let temporary := path ++ ".tmp"
      liftIO <| IO.FS.writeFile temporary json.compress
      liftIO <| IO.FS.rename temporary path
      if done then
        -- The structured snapshot records inconclusive smgmt attempts. Their
        -- summary must not be interpreted as a Lean elaboration error.
        withScope (fun scope => if smgmtRungs then
          { scope with opts := veil.violationIsError.set scope.opts false } else scope) do
          logVerificationResults stx results
        break
      liftIO <| IO.sleep 250) cancelTk
  let task ← (wrappedTask ()).asTask (prio := .dedicated)
  Command.logSnapshotTask { stx? := none, cancelTk? := cancelTk, task := task }

/- ## SMT-checked VC axioms

With Veil's default `veil.smt.trust`, a goal the SMT solver proves is closed
by `admit`, so nothing built on it can be audited. The invariant-transfer
mechanism (`VeilRefinement/GenTheorems.lean`) therefore declares such a goal of
the abstract model as an axiom: `#inveil_gen_theorems` adds one per abstract
verification condition the solver proved, stated exactly as that VC and named
as Veil names its theorem, and only after the SMT solver returned `unsat` for
it. Each such axiom is recorded here with a hash of its statement.
`#harness_audit` accepts exactly these axioms (and the three standard ones),
and names every one a proof uses. -/

/-- One axiom that stands for one SMT-proved verification condition. -/
structure SmtVCAxiom where
  /-- The axiom constant. -/
  name : Name
  /-- The Veil module whose VC it states, and that VC's name. -/
  veilModule : Name
  vc : Name
  /-- `Expr.hash` of the axiom's statement when it was added. -/
  typeHash : UInt64
  deriving Inhabited

-- Private: only `registerSmtVCAxiom` adds to it. (Agent-written Lean can run
-- no metaprogram at all, `lean_policy`; this keeps the entry point single.)
private initialize smtVCAxiomExt : SimplePersistentEnvExtension SmtVCAxiom (NameMap SmtVCAxiom) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.name e
    addImportedFn := fun es => es.foldl (fun m arr => arr.foldl (fun m e => m.insert e.name e) m) {} }

/-- Record an SMT VC axiom. Only `#inveil_gen_theorems` calls
this, right after the solver discharged the VC the axiom states. -/
def registerSmtVCAxiom (entry : SmtVCAxiom) : CoreM Unit :=
  modifyEnv (smtVCAxiomExt.addEntry · entry)

/-- Is `n` an axiom recorded by `registerSmtVCAxiom`, with an unchanged statement? -/
def isRegisteredSmtVCAxiom (env : Environment) (n : Name) : Bool :=
  match (smtVCAxiomExt.getState env).find? n, env.find? n with
  | some e, some (.axiomInfo info) => info.type.hash == e.typeHash
  | _, _ => false

/-- The Veil module whose VC the registered SMT VC axiom `n` states (with an unchanged statement). -/
def registeredSmtVCAxiomModule? (env : Environment) (n : Name) : Option Name :=
  match (smtVCAxiomExt.getState env).find? n, env.find? n with
  | some e, some (.axiomInfo info) => if info.type.hash == e.typeHash then some e.veilModule else none
  | _, _ => none

/-- `collectAxioms c`, with a cache that outlives the call. `collectAxioms`
caches only within one call, so auditing hundreds of generated theorems walks
the same local bridge lemmas and canonical theorems again for each. Imported constants go to
`collectAxioms`, which looks their axioms up instead of walking them; local ones
are walked here as it walks them (the kernel environment, private bodies). A
constant whose walk met one still in progress (a cycle, e.g. an inductive and
its constructors) is cached only once the cycle closes, so every cached entry
is complete. -/
partial def collectAxiomsCached (cache : IO.Ref (NameMap (Array Name))) (c : Name) : CoreM (Array Name) := do
  let rec go (inProgress : NameSet) (c : Name) : CoreM (Array Name × NameSet) := do
    if let some axs := (← cache.get).find? c then return (axs, {})
    if inProgress.contains c then return (#[], ({} : NameSet).insert c)
    let env ← getEnv
    if (env.getModuleIdxFor? c).isSome then
      let axs ← collectAxioms c
      cache.modify (·.insert c axs)
      return (axs, {})
    let (exprs, ctors, isAxiom) : Array Expr × Array Name × Bool :=
      match (env.setExporting false).checked.get.find? c with
      | some (.axiomInfo v)  => (#[v.type], #[], true)
      | some (.defnInfo v)   => (#[v.type, v.value], #[], false)
      | some (.thmInfo v)    => (#[v.type, v.value], #[], false)
      | some (.opaqueInfo v) => (#[v.type, v.value], #[], false)
      | some (.ctorInfo v)   => (#[v.type], #[], false)
      | some (.recInfo v)    => (#[v.type], #[], false)
      | some (.inductInfo v) => (#[v.type], v.ctors.toArray, false)
      | _                    => (#[], #[], false)
    let mut acc : NameSet := if isAxiom then ({} : NameSet).insert c else {}
    let mut pending : NameSet := {}
    for d in exprs.foldl (fun ns e => ns ++ e.getUsedConstants) ctors do
      let (axs, p) ← go (inProgress.insert c) d
      for ax in axs do acc := acc.insert ax
      for n in p do pending := pending.insert n
    pending := pending.erase c
    let result := acc.toArray.qsort Name.lt
    if pending.isEmpty then cache.modify (·.insert c result)
    return (result, pending)
  return (← go {} c).1

/-- The axioms an audited proof may depend on: the three standard ones, plus
the registered SMT VC axioms (which are reported). Returns the unsupported
axioms and the SMT VC axioms of `declName`. `collect` finds its axioms
(`collectAxioms`, or a cached equivalent). -/
def auditAxioms (declName : Name)
    (collect : Name → CoreM (Array Name) := fun n => collectAxioms n) : CoreM (Array Name × Array Name) := do
  let axioms ← collect declName
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let smt := axioms.filter (isRegisteredSmtVCAxiom env)
  let unsupported := axioms.filter fun name => !allowed.contains name && !smt.contains name
  return (unsupported, smt)

/-- Discharge a proof step with Veil's SMT solver and reconstruct the proof.
The trust setting is confined to this invocation. The usual axiom audit
still checks the resulting declaration. -/
macro "inveil_smt" : tactic =>
  `(tactic| set_option veil.smt.trust false in veil_smt)

syntax (name := harnessAudit) "#harness_audit" ident : command

@[command_elab harnessAudit]
def elabHarnessAudit : CommandElab := fun stx => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let (unsupported, smt) ← liftCoreM <| auditAxioms declName
  unless unsupported.isEmpty do
    throwError "Manual proof {declName} depends on unsupported axioms: {unsupported}"
  unless smt.isEmpty do
    logInfo m!"{declName} depends on {smt.size} SMT-checked VC axiom(s): {smt}"

/- ## Auditing every declaration of the attached proofs

`#harness_audit_begin` notes the declarations the file has made so far;
`#harness_audit_new` audits, as `#harness_audit` does, every declaration made
since: theorems and lemmas, but also definitions, instances and the auxiliary
declarations Lean makes for them, whatever their names or namespaces. An
attached proof is spliced between the two. -/

private initialize auditBaseline : IO.Ref (Option NameSet) ← IO.mkRef none

/-- The constants this file has declared, once the kernel has checked them all. -/
private def localConstants (env : Environment) : Array Name :=
  env.constants.foldStage2 (fun names name _ => names.push name) #[]

syntax (name := harnessAuditBegin) "#harness_audit_begin" : command

@[command_elab harnessAuditBegin]
def elabHarnessAuditBegin : CommandElab := fun _ => do
  let names := localConstants (← getEnv)
  auditBaseline.set (some (names.foldl (·.insert ·) {}))

syntax (name := harnessAuditNew) "#harness_audit_new" : command

private def auditNew (confirmation : Option String := none) : CommandElabM Unit := do
  let some before ← auditBaseline.get
    | throwError "#harness_audit_new: no #harness_audit_begin before it"
  let added := (localConstants (← getEnv)).filter (!before.contains ·)
  let mut bad : Array MessageData := #[]
  let mut smtAll : Array Name := #[]
  -- One walk of what the declarations share: each constant's axioms are found once for them all.
  let cache ← IO.mkRef {}
  for declName in added do
    let (unsupported, smt) ← liftCoreM <| auditAxioms declName (collectAxiomsCached cache)
    unless unsupported.isEmpty do
      bad := bad.push m!"{declName} depends on unsupported axioms: {unsupported}"
    smtAll := smt.foldl (fun acc n => if acc.contains n then acc else acc.push n) smtAll
  unless bad.isEmpty do
    throwError m!"Manual proofs depend on unsupported axioms:\n{MessageData.joinSep bad.toList "\n"}"
  unless smtAll.isEmpty do
    logInfo m!"The manual proofs depend on {smtAll.size} SMT-checked VC axiom(s): {smtAll}"
  if let some confirmation := confirmation then
    logInfo confirmation

@[command_elab harnessAuditNew]
def elabHarnessAuditNew : CommandElab := fun _ => auditNew

/-- Audit every new declaration and emit `confirmation` only after the audit succeeds. -/
syntax (name := harnessAuditNewConfirmed) "#harness_audit_new_confirmed " str : command

@[command_elab harnessAuditNewConfirmed]
def elabHarnessAuditNewConfirmed : CommandElab := fun stx => do
  let some confirmation := stx[1].isStrLit?
    | throwError "#harness_audit_new_confirmed expects a string literal"
  auditNew (some confirmation)

/-- `#harness_finite_fields in <command>`: the command (a validation profile's
`#model_check`), unless the current module has a field the explicit-state
checker cannot tell apart (`Veil.ModelChecker.Refinement.requireFiniteFields`):
then an error naming it, and the search never starts. A `#model_check` on a
theory whose assumptions a proof established (`#assumptions_hold_for`) runs
without evaluating them (`withoutAssumptions`). -/
syntax (name := harnessFiniteFields) "#harness_finite_fields " ("omit_empty_theory ")? "in" command : command

@[command_elab harnessFiniteFields]
def elabHarnessFiniteFields : CommandElab := fun stx => do
  let mod ← getCurrentModule
  Veil.ModelChecker.Refinement.requireFiniteFields mod "#model_check"
  let cmd := stx[3]
  -- `#model_check (mode)? inst (theory)? config (assumptions_hold_by)?`
  -- The empty theory disambiguates the following config when parsing. Let
  -- Veil diagnose missing fields before launching a search once parsing is done.
  let cmd := if !stx[1].isNone && cmd.getKind == ``Veil.modelCheck then
      if let `({}) := (⟨cmd[3][0]⟩ : Term) then cmd.setArg 3 (mkNullNode #[]) else cmd
    else cmd
  let firstInstanceId ← liftIO Veil.ModelChecker.Concrete.nextInstanceId.get
  if cmd.getKind == ``Veil.modelCheck && !cmd[3].isNone then
    let thy : Term := ⟨cmd[3][0]⟩
    if let some th ← liftTermElabM (Veil.ModelChecker.Refinement.witnessedTheory? mod.name thy) then
      logInfo m!"#model_check: the assumptions of {mod.name} hold for {th} (#assumptions_hold_for); \
        the search does not evaluate them"
      Veil.ModelChecker.Refinement.withoutAssumptions (elabCommand cmd)
    else if ← Veil.ModelChecker.Refinement.hasConfiguredAssumptions mod ⟨cmd[2]⟩ thy then
      logInfo m!"#model_check: a kernel-checked proof establishes the assumptions of {mod.name} for this instance"
      Veil.ModelChecker.Refinement.withoutAssumptions (elabCommand cmd)
    else
      elabCommand cmd
  else
    elabCommand cmd
  -- Elaboration can log errors after registering progress but before starting a worker.
  if (← MonadLog.hasErrors) && firstInstanceId < (← liftIO Veil.ModelChecker.Concrete.nextInstanceId.get) then
    liftIO <| Veil.ModelChecker.Concrete.finishProgress firstInstanceId
      (Json.mkObj [("result", "error")])

/- The outcome of the last `#model_check` in this file, for headless callers:
   the checker's own result JSON plus its per-action statistics, which the
   one-line infoview summary leaves out. Read from Veil's progress registry. -/
syntax (name := harnessModelCheckResult) "#harness_model_check_result" : command

/- A validation profile runs asynchronously in Veil. Keep progress outside the
search task and request cancellation early enough for the fenced printer to
report, including when a parallel BFS is still finishing its current layer. -/
def validationTimeCut (progress : Veil.ModelChecker.Concrete.Progress) : Json :=
  let metrics := match progress.details with | .modelCheck m => m | _ => {}
  Json.mkObj ([("result", Json.str "budget_exhausted"),
    ("termination_reason", Json.mkObj [("kind", "time_limit")]),
    ("explored_states", toJson metrics.distinctStates), ("states_found", toJson metrics.statesFound),
    ("frontier_depth", toJson metrics.diameter), ("frontier_size", toJson metrics.queue),
    ("action_statistics", toJson metrics.actionStats), ("all_action_labels", toJson metrics.allActionLabels)] ++
    if metrics.diameter == 0 then [] else [("completed_depth", toJson (metrics.diameter - 1))])

elab "#harness_validation_budget " epoch:num file:str duration?:(num)? : command => liftIO do
  let instanceId ← Veil.ModelChecker.Concrete.nextInstanceId.get
  let duration := duration?.map (·.getNat)
  let _ ← IO.asTask (prio := .dedicated) do
    let mut deadline := epoch.getNat
    let mut started := false
    repeat
      let some refs ← Veil.ModelChecker.Concrete.getProgressRefs instanceId
        | IO.sleep 20; continue
      if (← refs.resultRef.get).isSome then return
      let progress ← refs.progressRef.get
      let json := validationTimeCut progress
      let temp := file.getString ++ ".tmp"
      IO.FS.writeFile temp json.compress
      IO.FS.rename temp file.getString
      let now ← Std.Time.Timestamp.now
      let nowMs := now.toMillisecondsSinceUnixEpoch.val.toNat
      if !started then
        if let some ms := duration then deadline := min deadline (nowMs + ms)
        started := true
      if nowMs ≥ deadline then
        refs.cancelToken.set
        if !(← refs.violationFound.get) && (← refs.resultRef.get).isNone then
          refs.resultRef.set (some json)
        return
      IO.sleep 100
  pure ()

/-- Attach the search statistics shared by the validation and native safety paths. -/
def modelCheckResultWithMetrics (result : Json)
    (metrics : Veil.ModelChecker.Concrete.ModelCheckProgress) : Json :=
  let json := result
    |>.setObjVal! "action_statistics" (toJson metrics.actionStats)
    |>.setObjVal! "all_action_labels" (toJson metrics.allActionLabels)
  match json.getObjValD "result" with
    | .str "no_violation_found" =>
      if (json.getObjValD "termination_reason").getObjValD "kind" ==
          Json.str "explored_all_reachable_states" then
        let depth := if metrics.distinctStates == 0 then Json.null else toJson metrics.diameter
        json.setObjVal! "completed_depth" depth
      else json
    | .str "found_violation" =>
      let json := json.setObjVal! "explored_states" (toJson metrics.distinctStates)
      match ((json.getObjValD "trace").getObjValD "states").getArr? with
      | .ok states => json.setObjVal! "depth" (toJson (states.size - 1))
      | .error _ => json
    | _ => json

@[command_elab harnessModelCheckResult]
def elabHarnessModelCheckResult : CommandElab := fun _ => liftIO do
  let next ← Veil.ModelChecker.Concrete.nextInstanceId.get
  if next == 0 then
    throw (IO.userError "#harness_model_check_result: no #model_check has run in this file")
  let some refs ← Veil.ModelChecker.Concrete.getProgressRefs (next - 1)
    | throw (IO.userError "#harness_model_check_result: the last model check left no record")
  let mut result ← refs.resultRef.get
  while result.isNone do
    IO.sleep 100
    result ← refs.resultRef.get
  let progress ← refs.progressRef.get
  -- `progress_history`: the search's progress at each new BFS frontier, from which
  -- `validation.bfs_levels` reads the number of distinct states per level.
  let metrics := match progress.details with | .modelCheck metrics => metrics | _ => {}
  let json := (modelCheckResultWithMetrics (result.getD Json.null) metrics)
    |>.setObjVal! "progress_history" (toJson metrics.history)
  IO.println s!"Model check result: {json.compress}"

/- ## A hand proof's premises by name

`unveil` gives a hand proof the invariant it assumes as one conjunction,
`hinv`, simplified together with the goal. A proof that takes a clause out of
it by position (`hinv.2.1`, an `obtain ⟨-, -, h, …⟩`) breaks when a clause
is added or removed, and the simplification may merge or drop conjuncts.
`unveil_named` splits the invariant before anything is simplified, while it
is still `Invariants th st`, the conjunction of the module's clauses in
order: one hypothesis per clause, `h_<clause>`, named by the clauses as they
are when the proof is checked. Then it does what `unveil` does on a goal it
cannot take apart locally (`veil_wp`, `veil_concretize_wp`, the cleanup). A
proof that names the clauses it uses survives the others changing.

`unveil_named [c₁, c₂]` keeps only those clauses' hypotheses: the proof then
depends on no other clause, which an incremental check relies on to reuse it
while the others change (`smt_cache`).

`unveil_named (assumptions := [a₁, a₂])` replaces `has` with the selected
model assumptions `h_a₁` and `h_a₂`. An empty list drops `has` entirely.
Omitting the option keeps the usual conjunction `has`.

For joint VCs with a shared local form, each later goal takes the earlier
clauses' post-states as premises. The final `simp` pass on each target uses
typeclass synthesis and skips recursive simplification of rule side
conditions, which can repeatedly traverse those quantified premises. -/

/-- The hypothesis name of clause `clause` (`h_<clause>`). -/
def namedPremise (clause : Name) : Name := InVeil.premiseName clause

/- ## A temporal proof's invariant clauses by name

`prove_temporal_by` enters Lentil's proof mode with the whole safety invariant
as `hInv : □⌜Invariants⌝`.  Taking that conjunction apart by position makes a
temporal proof depend on the declaration order of otherwise unrelated clauses.
`temporal_named_invariants [c₁, c₂]` adds one proof-mode hypothesis for
each selected clause, `h_<clause> : □⌜clause⌝`, while retaining `hInv`.
Omitting the list selects every clause.  This is an explicit tactic: a temporal
proof that does not call it is unaffected if a model's invariant has a shape
the tactic cannot split.  Selecting only the clauses the proof uses also avoids
projecting a large invariant in full.  The projections are generated from the
current module whenever the proof is checked, so a proof that uses the named
hypotheses survives other clauses being inserted, removed, or reordered. -/

syntax (name := temporalNamedProjection) "__temporal_named_projection " ident : tactic

open Lean Elab Tactic Meta in
@[tactic temporalNamedProjection]
def elabTemporalNamedProjection : Tactic := fun stx => withMainContext do
  let mod ← getCurrentModule (errMsg := m!"temporal_named_invariants runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  let clause := stx[1].getId
  let some index := clauses.findIdx? (· == clause)
    | throwErrorAt stx[1] "temporal_named_invariants: no clause {clause}"
  let some decl := (← getLCtx).findFromUserName? `__temporal_invariant
    | throwError "temporal_named_invariants: its projection proof has no invariant hypothesis"
  let whole ← whnf decl.type
  let some parts := harnessSpine whole clauses.size
    | throwError "temporal_named_invariants: the invariant did not split into the module's clauses"
  let proof := (harnessProjections decl.toExpr parts)[index]!.2
  let goal ← getMainGoal
  unless ← isDefEq (← inferType proof) (← goal.getType) do
    throwError "temporal_named_invariants: the projection for {clause} has type {← inferType proof}, not {← goal.getType}"
  goal.assign proof
  replaceMainGoal []

syntax (name := temporalNamedInvariants) "temporal_named_invariants" (" [" ident,* "]")? : tactic

open Lean Elab Tactic Meta in
@[tactic temporalNamedInvariants]
def elabTemporalNamedInvariants : Tactic := fun stx => do
  let mod ← getCurrentModule (errMsg := m!"temporal_named_invariants runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  let selected := if stx[1].isNone then clauses else
    clauses.filter fun clause => stx[1][1].getSepArgs.any (·.getId == clause)
  if !stx[1].isNone then
    for id in stx[1][1].getSepArgs do
      unless clauses.contains id.getId do
        throwErrorAt id "temporal_named_invariants: no clause {id.getId}; the clauses are {clauses.toList}"
  for clause in selected do
    withMainContext do
      let current ← getMainGoal
      let target ← Lentil.ProofMode.cleanupAnnotAndMore (← current.getType)
      let_expr Lentil.ProofMode.Entails σ hypsExpr goal := target
        | throwError "temporal_named_invariants: the goal is not a temporal proof-mode sequent"
      let some (hypType, hyps) ← Lentil.ProofMode.recognizeHypsList hypsExpr
        | throwError "temporal_named_invariants: failed to read the temporal hypotheses"
      let some (_, invPred) := hyps.find? (fun (name, _) => name == "hInv")
        | throwError "temporal_named_invariants: the temporal context has no `hInv` hypothesis"
      unless invPred.getAppFn.constName? == some ``Lentil.always do
        throwError "temporal_named_invariants: `hInv` is not always-prefixed"
      let invState := invPred.getAppArgs.back!
      unless invState.getAppFn.constName? == some ``Lentil.state_pred do
        throwError "temporal_named_invariants: `hInv` does not contain a state predicate"
      let invFn := invState.getAppArgs.back!
      let index := mod.invariants.findIdx (fun assertion => assertion.name == clause)
      let namedPred ← withLocalDeclD `st σ fun st => do
        -- With a single clause, reduction reaches its body. Keep the `getFrom st`
        -- projections that `unveil_temporal` replaces with field variables.
        let whole ← whnfR (mkApp invFn st)
        let some parts := harnessSpine whole mod.invariants.size
          | throwError "temporal_named_invariants: the invariant did not split into the module's clauses"
        let clauseFn ← mkLambdaFVars #[st] parts[index]!
        let statePred ← mkAppM ``Lentil.state_pred #[clauseFn]
        mkAppM ``Lentil.always #[statePred]
      let proof ← mkAppOptM ``Lentil.ProofMode.Entails_have_or_suffices
        #[some σ, some hypsExpr, some goal, some (toExpr (toString (namedPremise clause))), some namedPred]
      let premiseType ← mkAppM ``Lentil.ProofMode.Entails #[hypsExpr, namedPred]
      let appended ← Lentil.ProofMode.toHypsList hypType
        (hyps ++ [(toString (namedPremise clause), namedPred)])
      let continuationType ← mkAppM ``Lentil.ProofMode.Entails #[appended, goal]
      let premise ← mkFreshExprSyntheticOpaqueMVar premiseType
      let continuation ← mkFreshExprSyntheticOpaqueMVar continuationType
      current.assign (mkApp2 proof premise continuation)
      replaceMainGoal [premise.mvarId!, continuation.mvarId!]
    Tactic.focusAndDone <| evalTactic (← `(tactic| (
      tclear * - $(mkIdent `hInv);
      tmonotone;
      unfold Lentil.ProofMode.Entails;
      intro $(mkIdent `__temporal_execution) $(mkIdent `__temporal_index) $(mkIdent `__temporal_invariant);
      __temporal_named_projection $(mkIdent clause):ident)))
    Lentil.ProofMode.postDSimpAfterApplyingReflectionTheorem #[``List.cons_append, ``List.nil_append]
    evalTactic (← `(tactic|
      tdsimp only [$(mkIdent clause):ident] at $(mkIdent (namedPremise clause)):ident))

/-- Expose named premises and the field-level goal.
Use `(fold_ghosts := true)` to keep ghost functions folded. -/
syntax (name := unveilNamed) "unveil_named" (" [" ident,* "]")?
  (atomic(" (" &"assumptions") " := " "[" ident,* "]" ")")?
  (" (" &"fold_ghosts" " := " &"true" ")")? : tactic

open Lean Elab Tactic Meta in
/-- Replace `has` with projections of the selected assumptions. In the ordinary VC
the projections still have the assumption constants as their types' heads. In a
joint or derivation goal's local form, match against their simplified cores. -/
def unveilNamedAssumptions (mod : Veil.Module) (names kept : Array Name) (localForm : Bool)
    (g : MVarId) : MetaM MVarId := g.withContext do
  let some decl := (← getLCtx).findFromUserName? `has
    | if kept.isEmpty then return g else throwError "unveil_named: the goal has no assumptions hypothesis `has`"
  if kept.isEmpty then return ← g.clear decl.fvarId
  let whole ← instantiateMVars decl.type
  let parts ← if localForm then
    -- The cores identify the conjuncts; only projections of the original hypothesis enter the proof.
    withoutModifyingEnv do
      Term.TermElabM.run' (harnessAssumptionCores mod kept)
      match ← harnessLocate mod.name decl.toExpr whole kept (what := "assumption") with
      | .ok parts => pure parts
      | .error problem => throwError "unveil_named: {problem}"
  else
    let some body ← unfoldDefinition? whole
      | throwError "unveil_named: cannot unfold the goal's assumptions"
    let some parts := harnessSpine body.headBeta names.size
      | throwError "unveil_named: the goal's assumptions did not split into the module's assumptions"
    let parts := (harnessProjections decl.toExpr parts).zip names
    parts.filterMapM fun ((p, pf), n) => do
      unless p.consumeMData.getAppFn.constName? == some (mod.name ++ n) do
        throwError "unveil_named: expected assumption {n}, found {p}"
      return if kept.contains n then some (n, p, pf) else none
  harnessReplaceHyp g decl.fvarId <| parts.map fun (n, p, pf) =>
    { userName := namedPremise n, «type» := p, value := pf }

open Lean Elab Tactic Meta in
/-- In a joint goal's one local form (`InVeil.jointUnveil`): the invariant
hypothesis `hinv` as one hypothesis `h_<clause>` per clause (of `kept`, when
given), each a projection of it, found as `harness_split_clauses` finds them. -/
def jointNamedPremises (kept? : Option (Array Name)) (g : MVarId) : TacticM MVarId := g.withContext do
  let mod ← getCurrentModule (errMsg := m!"unveil_named runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  let some decl := (← getLCtx).findFromUserName? `hinv | return g
  let whole ← instantiateMVars decl.type
  if whole.headBeta.isConstOf ``True || clauses.isEmpty then return g
  let parts ← match harnessSpine whole clauses.size with
    | some parts => pure ((harnessProjections decl.toExpr parts).zip clauses |>.map fun ((p, pf), n) => (n, p, pf))
    | none => match ← harnessLocate mod.name decl.toExpr whole clauses with
      | .ok parts => pure parts
      | .error problem => throwError "unveil_named: the invariant did not split into the module's clauses: {problem}"
  let hyps := parts.filter (fun (n, _, _) => kept?.all (·.contains n)) |>.map fun (n, p, pf) =>
    { userName := namedPremise n, «type» := p, value := pf : Hypothesis }
  let (_, g) ← g.assertHypotheses hyps
  g.clear decl.fvarId

open Lean Elab Tactic Meta in
/-- Every open goal with each model field's type in plain form, as Veil's synthesizer gives it to
lean-smt (`Veil.Synthesizer.unfoldCanonicalFields`): `ℤ` in place of `CanonicalField [] ℤ`, so that
`omega` and `grind` see a field comparison as one on `ℤ`. Definitional: nothing else changes. -/
def unfoldFieldTypes : TacticM Unit := do
  let goals ← getGoals
  setGoals (← goals.mapM fun g => do
    if ← g.isAssigned then return g else Veil.Synthesizer.unfoldCanonicalFields g)

open Lean Elab Tactic Meta in
@[tactic unveilNamed]
def elabUnveilNamed : Tactic := fun stx => do
  let mod ← getCurrentModule (errMsg := m!"unveil_named runs inside a Veil module")
  let clauses := mod.invariants.map (·.name)
  let kept? : Option (Array Name) := if stx[1].isNone then none
    else some ((stx[1][1].getSepArgs).map (·.getId))
  if let some kept := kept? then
    for name in kept do
      unless clauses.contains name do
        throwErrorAt stx m!"unveil_named: no clause {name}; the clauses are {clauses.toList}"
  let assumptions := mod.assumptions.map (·.name)
  let chosen? : Option (Array Name) ← if stx[2].isNone then pure none else do
    let ids := stx[2][4].getSepArgs
    for id in ids do
      unless assumptions.contains id.getId do
        throwErrorAt id m!"unveil_named: no assumption {id.getId}; the assumptions are {assumptions.toList}"
    pure <| some (assumptions.filter fun name => ids.any (·.getId == name))
  let ghosts := if stx[3].isNone then InVeil.ghostFunctions mod else #[]
  let normalize := InVeil.unfoldHandProofGhostReads ghosts
  let splitAssumptions (localForm : Bool) (g : MVarId) : MetaM MVarId :=
    match chosen? with
    | none => pure g
    | some chosen => unveilNamedAssumptions mod assumptions chosen localForm g
  -- A derivation's goal (`derive`): its sources in this state, from its own local form.
  if (← withMainContext do InVeil.deriveGoal? (← getMainTarget)).isSome then
    InVeil.deriveUnveil kept? (splitAssumptions true) normalize
    unfoldFieldTypes
    return
  -- A joint goal (`prove_veil_invariant_goals`): one goal per clause, from one local form.
  if ← InVeil.jointGoal? (← getMainGoal) then
    InVeil.jointUnveil (jointNamedPremises kept?) (evalTactic stx) (splitAssumptions true) normalize
    unfoldFieldTypes
    return
  evalTactic (← `(tactic| veil_intros))
  let hinv := mkIdent `hinv
  -- An initializer goal assumes no invariant (its `hinv` is `True`): there is nothing to split.
  let present ← withMainContext do
    let some decl := (← getLCtx).findFromUserName? `hinv | return false
    return !(← instantiateMVars decl.type).headBeta.isConstOf ``True
  if present && !clauses.isEmpty then
    let ids := clauses.map (mkIdent ∘ namedPremise)
    -- By projections, not `obtain`: `rcases` puts the goal's target, the action's whole
    -- unexpanded `wp`, in weak head normal form, which on a large action does not end.
    for id in ids.pop do
      evalTactic (← `(tactic| have $id:ident := $hinv:ident.1))
      evalTactic (← `(tactic| replace $hinv:ident := $hinv:ident.2))
    evalTactic (← `(tactic| have $(ids.back!):ident := $hinv:ident))
    evalTactic (← `(tactic| clear $hinv:ident))
    -- Each hypothesis must be its clause, applied: `Invariants` is the
    -- clauses' conjunction in order (`Module.assembleAssertions`).
    withMainContext do
      for name in clauses do
        let some decl := (← getLCtx).findFromUserName? (namedPremise name)
          | throwError "unveil_named: the invariant did not split into the module's clauses"
        let head := (← instantiateMVars decl.type).getAppFn.constName?
        unless head.any (fun c => c.componentsRev.head? == name.componentsRev.head?) do
          throwError "unveil_named: the hypothesis for clause {name} is {decl.type}, not that clause. \
            `unveil_named` starts the proof of the goal's theorem (as `export_goal` exports it), \
            not a proof `unveil` has started, as in `prove_veil_invariant_goal`"
    if let some kept := kept? then
      for name in clauses do
        unless kept.contains name do
          evalTactic (← `(tactic| clear $(mkIdent (namedPremise name)):ident))
  liftMetaTactic fun g => return [← splitAssumptions false g]
  evalTactic (← `(tactic| (veil_wp; __veil_neutralize_decidable_inst at *)))
  if ghosts.isEmpty then
    evalTactic (← `(tactic| veil_concretize_wp))
  else
    -- Use Veil's concretization sequence, exposing ghost reads once the named
    -- clauses have unfolded and before replacing their field reads by locals.
    unless veil.smt.trust.get (← getOptions) do
      evalTactic (← `(tactic| veil_infer_nonempty))
    let simplify ← Veil.elabSimplifyBeforeConcretizeWp false true
    evalTactic (← `(tactic| ($simplify)))
    normalize
    evalTactic (← `(tactic| (
      __veil_neutralize_decidable_inst at *
      __veil_concretize_state_wp
      __veil_concretize_fields_wp)))
  -- The rest of `unveil` (`elabVeilHuman`'s cleanup).
  evalTactic (← `(tactic| (
    open Classical in veil_simp +instances only [↓ Veil.letEq_decide_eq_ite, smtSimp] at *
    veil_intro_ho
    try veil_infer_nonempty
    veil_clear
    veil_simp +instances at *)))
  unless (← IO.getEnv "INVEIL_REPLAY_FOLDED_FIELDS") == some "1" do
    unfoldFieldTypes
