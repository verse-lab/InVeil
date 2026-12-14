import VeilRefinement.Checker
import VeilRefinement.Window

/-! Seeded random walks over the same wrapped, budgeted system the BFS explores.
At every visited state all outgoing transitions are checked, not only the one
taken, so a walk checks the refinement obligation of each state it visits, and
a caller's step check (`simulate`'s `edge`) on every step out of it. Walk
`i` draws from `mkStdGen (walkSeed seed i)`: a seed and a configuration determine
every walk, so a counterexample is reproducible from the reported seed; and
the values a pick draws from a window at each state (`VeilRefinement.Window`,
salted by that seed and the step's position, `Window.stepSalt`). The distinct-state stall
reads states by their hash: on a windowed model (`Model.window`), the hash of
their fields' values on the window's points. -/

namespace Veil.ModelChecker.Refinement
open Lean Veil.ModelChecker Veil.ModelChecker.Concrete Veil.ModelChecker.Simulation

private structure Walk (ρ σ κ : Type) where
  path : Trace ρ σ κ
  /-- Position of the initial state, and of each step among the successes. -/
  initIdx : Nat
  stepIdxs : Array Nat
  violation : Option ViolationKind := none
  /-- The step checks (`simulate`'s `edge`) that `path.failingStep` failed. -/
  edge : List Name := []
  /-- The walk ran out of time before reaching its end. -/
  timedOut : Bool := false
  /-- The walk was cancelled before reaching its end. -/
  cancelled : Bool := false
  /-- The walks' coverage stopped growing before it reached its end (`coverageStalled`). -/
  stalled : Bool := false

/-- What a run's walks covered. -/
structure Coverage where
  taken : Std.HashMap Name Nat := {}
  checked : Std.HashMap Name Nat := {}
  exhausted : List Name := []
  /-- Steps taken per (action, how the map observed the step: `matchClass`). -/
  classes : Std.HashMap (Name × Name) Nat := {}
  /-- When (`IO.monoMsNow`) a pair of `classes` was last taken for the first time. -/
  lastNew : Nat := 0

/-- Whether the walks' coverage stopped growing: no action, and no (action,
observed class) pair, was taken for the first time in the last `window` ms
(0: never). Walks that keep finding states can still stop finding new kinds of
steps; this bounds the time spent walking after that, not what is missed. -/
def coverageStalled (window now lastNew : Nat) : Bool :=
  window != 0 && now - lastNew ≥ window

def coverageStallJson (window sinceNew actionsFired actionsTotal classesFired : Nat) : Json :=
  Json.mkObj [("kind", "coverage_stall"), ("window_ms", toJson window), ("since_new_ms", toJson sinceNew),
    ("actions_fired", toJson actionsFired), ("actions_total", toJson actionsTotal),
    ("classes_fired", toJson classesFired)]

/-- Count a step of `pair` (action, observed class) taken at `now`; whether
the pair is new. -/
def Coverage.take (c : Coverage) (pair : Name × Name) (now : Nat) : Coverage × Bool :=
  let fresh := !c.classes.contains pair
  ({ c with taken := c.taken.insert pair.1 (c.taken.getD pair.1 0 + 1)
            classes := c.classes.insert pair (c.classes.getD pair 0 + 1)
            lastNew := if fresh then now else c.lastNew }, fresh)

/-- The reason to stop at `now`, `window` ms after the walks of a model with
`total` actions last took a new pair, if they have (`coverageStalled`). -/
def Coverage.stall (c : Coverage) (window now total : Nat) : Option Json :=
  if !coverageStalled window now c.lastNew then none else
  let fired := c.taken.fold (fun n _ k => if k == 0 then n else n + 1) 0
  some (coverageStallJson window (now - c.lastNew) fired total c.classes.size)

/-- One (action, observed class) pair per line: what a walk worker of a
parallel run hands its parent for the coverage stall (`Native.parallelWalks`). -/
def coverageLine (pair : Name × Name) : String := s!"{pair.1}\t{pair.2}"

/-- Replace `file` whole with `pairs`, one per line (`coverageLine`), so that a
reader never sees half of it. -/
def writeCoverage (file : String) (pairs : Array (Name × Name)) : IO Unit := do
  IO.FS.writeFile (file ++ ".tmp") (String.intercalate "\n" (pairs.toList.map coverageLine))
  IO.FS.rename (file ++ ".tmp") file

/-- Past this many distinct states the stall rule is off: a space that large
is not one whose walks have stopped finding states, and the set stays small. -/
def stallStateCap : Nat := 4194304

/-- The distinct states the walks of one process saw (their hashes, the
budget's counters left out) and the steps they took: what the stall rule
(`Config.stallSteps`) reads. -/
structure Seen where
  hashes : Std.HashSet UInt64 := {}
  steps : Nat := 0
  /-- `steps` when the last new state was seen. -/
  lastNew : Nat := 0
  /-- More than `stallStateCap` distinct states: the rule is off. -/
  overflow : Bool := false

/-- Note a state reached after `steps` steps. -/
@[inline] def Seen.note (seen : Seen) (h : UInt64) : Seen :=
  if seen.overflow || seen.hashes.contains h then seen
  else if seen.hashes.size ≥ stallStateCap then { seen with overflow := true, hashes := {} }
  else { seen with hashes := seen.hashes.insert h, lastNew := seen.steps }

/-- Whether walks stopped finding states: `steps - lastNew` steps found none,
and that is at least `min` and at least `lastNew`, the steps it took to find
them all. It cannot tell a state reachable only along a long, improbable path
from one that does not exist: it bounds the time, not what is missed. -/
def stalled (min steps lastNew : Nat) : Bool :=
  min != 0 && steps - lastNew ≥ Nat.max min lastNew

def stalledJson (found steps lastNew : Nat) : Json :=
  Json.mkObj [("kind", "no_new_states"), ("distinct_states", toJson found),
    ("steps", toJson steps), ("steps_since_new", toJson (steps - lastNew))]

/-- What a walk worker of a parallel run saw, for its parent to replay the
stall rule exactly as one process applies it (`Native.parallelWalks`): where
each state was first seen, as (walk index, steps into that walk), and how many
steps each walk took. -/
structure Sightings where
  first : Std.HashMap UInt64 (Nat × Nat) := {}
  lengths : Array (Nat × Nat) := #[]
  overflow : Bool := false

@[inline] def Sightings.note (sight : Sightings) (h : UInt64) (walk step : Nat) : Sightings :=
  if sight.overflow || sight.first.contains h then sight
  else if sight.first.size ≥ stallStateCap then { sight with overflow := true, first := {} }
  else { sight with first := sight.first.insert h (walk, step) }

/-- Little-endian 64-bit words: what a walk worker hands its parent. -/
def wordsBytes (words : Array UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (words.size * 8)
  for w in words do
    for i in [0:8] do
      out := out.push (w >>> (UInt64.ofNat (8 * i))).toUInt8
  return out

def bytesWords (bytes : ByteArray) : Array UInt64 := Id.run do
  let mut out := Array.mkEmpty (bytes.size / 8)
  for k in [0:bytes.size / 8] do
    let mut w : UInt64 := 0
    for i in [0:8] do
      w := w ||| ((bytes.get! (8 * k + i)).toUInt64 <<< (UInt64.ofNat (8 * i)))
    out := out.push w
  return out

/-- Write `sight` to `file` (hash, walk, step triples) and `file.walks`
(walk, length pairs). -/
def Sightings.write (sight : Sightings) (file : String) : IO Unit := do
  IO.FS.writeBinFile file <| wordsBytes <| sight.first.fold (init := #[]) fun out h (walk, step) =>
    out.push h |>.push (UInt64.ofNat walk) |>.push (UInt64.ofNat step)
  IO.FS.writeBinFile (file ++ ".walks") <| wordsBytes <| sight.lengths.foldl (init := #[]) fun out (walk, n) =>
    out.push (UInt64.ofNat walk) |>.push (UInt64.ofNat n)

private def bump (m : Std.HashMap Name Nat) (n : Name) : Std.HashMap Name Nat :=
  m.insert n (m.getD n 0 + 1)

/-- A walk's trace with the observed classes taken off its labels. -/
private def unclass (t : Trace ρ σ (κ × Name)) : Trace ρ σ κ where
  «theory» := t.theory
  initialState := t.initialState
  steps := t.steps.map fun s => { transitionLabel := s.transitionLabel.1, nextState := s.nextState }
  failingStep := t.failingStep.map fun s => { transitionLabel := s.transitionLabel.1, nextState := s.nextState }

private def Walk.unclass (w : Walk ρ σ (κ × Name)) : Walk ρ σ κ :=
  { path := Refinement.unclass w.path, initIdx := w.initIdx, stepIdxs := w.stepIdxs, violation := w.violation,
    edge := w.edge, timedOut := w.timedOut, cancelled := w.cancelled, stalled := w.stalled }

private def choose (gen : StdGen) (n : Nat) : Nat × StdGen := randNat gen 0 (n - 1)

/-- SplitMix64's finaliser, a bijection on 64 bits. -/
private def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- The generator seed of walk `i` of a run seeded with `seed`: element `i` of
the SplitMix64 stream started at `seed`. Lean's `mkStdGen` must not see
consecutive seeds: for `s < 2^31` the first draw of `mkStdGen (s + 1)` is that
of `mkStdGen s` plus 40014, so `seed + i` made the initial-state choice of
consecutive walks nearly constant (all 50,000 walks started in the same one of
6 initial states), and runs with nearby seeds replayed each other's walks. -/
def walkSeed (seed i : Nat) : Nat :=
  (mix64 (mix64 (UInt64.ofNat seed) + UInt64.ofNat i * 0x9e3779b97f4a7c15)).toNat

/-- One walk of at most `maxSteps` steps. Stops at the first state with a failing
transition, a step out of it that fails `edge`, or a deadlock; looks at the
deadline and the cancel token before each step, so that a run handed over to
its compiled form stops within a step. -/
private def walk {ρ σ κ : Type} [Hashable σ] {th₀ : ρ} (sys : System ρ (BudgetState σ) (κ × Name) th₀)
    (params : SearchParameters ρ (BudgetState σ)) (th : ρ) (kind : κ → Name)
    (inits : List (BudgetState σ)) (seed maxSteps : Nat) (deadline : Option Nat)
    (cancelToken : IO.CancelToken) (cov : IO.Ref Coverage) (seen : Option (IO.Ref Seen))
    (sight : Option (IO.Ref Sightings)) (walkIndex : Nat) (stallMs : Nat) (coverageFile : String)
    (edge : Option (σ → κ → σ → List Name)) : IO (Walk ρ (BudgetState σ) (κ × Name)) := do
  let (initIdx, gen) := choose (mkStdGen seed) inits.length
  let mut gen := gen
  let some first := inits[initIdx]? | throw (IO.userError "no initial states")
  let mut cur := first
  if let some ref := seen then ref.modify (·.note (hash first.state))
  if let some ref := sight then ref.modify (·.note (hash first.state) walkIndex 0)
  let mut w : Walk ρ (BudgetState σ) (κ × Name) :=
    { path := { «theory» := th, initialState := cur, steps := #[] }, initIdx, stepIdxs := #[] }
  let bad := violatedInvariantNames params th cur
  if !bad.isEmpty then return { w with violation := some (.safetyFailure bad) }
  for _ in [0:maxSteps] do
    let now ← if deadline.isSome || stallMs != 0 then IO.monoMsNow else pure 0
    if deadline.any (now ≥ ·) then return { w with timedOut := true }
    if coverageStalled stallMs now (← cov.get).lastNew then return { w with stalled := true }
    if ← cancelToken.isSet then return { w with cancelled := true }
    -- The picks of a window draw at this state, from this walk's seed and position.
    let ts ← Window.salted (Window.stepSalt seed w.path.steps.size) fun _ => sys.tr th cur
    let labels := ts.successes.map (kind ·.1.1) ++ ts.failures.map (kind ·.label.1)
    cov.modify fun c => { c with checked := labels.foldl bump c.checked }
    if let f :: _ := ts.failures then
      return { w with
        path := { w.path with failingStep := some { transitionLabel := f.label, nextState := f.state } }
        violation := some (.assertionFailure f.error) }
    if let some check := edge then
      if let some (label, post, failed) := ts.successes.findSome? fun (label, post) =>
          match check cur.state label.1 post.state with
          | [] => none
          | failed => some (label, post, failed) then
        return { w with
          path := { w.path with failingStep := some { transitionLabel := label, nextState := post } }
          edge := failed }
    if ts.successes.isEmpty then
      if !params.terminating.holdsOn th cur then return { w with violation := some .deadlock }
      return w
    let (idx, gen') := choose gen ts.successes.length
    gen := gen'
    let some (label, post) := ts.successes[idx]? | return w
    let fresh ← cov.modifyGet fun c => let (c, fresh) := c.take (kind label.1, label.2) now; (fresh, c)
    if fresh && !coverageFile.isEmpty then
      let pairs := (← cov.get).classes.fold (init := #[]) fun out k _ => out.push k
      try writeCoverage coverageFile pairs catch _ => pure ()
    cur := post
    if let some ref := seen then ref.modify fun s => { s with steps := s.steps + 1 }.note (hash post.state)
    w := { w with path := w.path.push { transitionLabel := label, nextState := post },
                  stepIdxs := w.stepIdxs.push idx }
    if let some ref := sight then ref.modify (·.note (hash post.state) walkIndex w.path.steps.size)
    let bad := violatedInvariantNames params th cur
    if !bad.isEmpty then return { w with violation := some (.safetyFailure bad) }
  return w

/-- The picks of a walk (generator seed `seed`) from a pick source aligned
with the walked system, each step's transitions computed with the window draws
the walk made there (`Window.stepSalt`), taken only where the state found
there has the hash of the walked one. That hash is a guard against a
misaligned source, not an identity: on a field the checker cannot tell apart
it is weaker (constant there), and the position and the draws align them. -/
private def picksOf [Hashable σ] (src : PickSource σ κ) (w : Walk ρ σ κ) (seed : Nat) : IO TracePicks := do
  let initialState := src.initStates[w.initIdx]?.bind fun (s, p) =>
    if hash s == hash w.path.initialState then some p else none
  let pres := w.path.initialState :: w.path.steps.toList.map (·.nextState)
  let mut steps := #[]
  for (((pre, idx), step), j) in ((pres.zip w.stepIdxs.toList).zip w.path.steps.toList).zipIdx do
    let ts ← Window.salted (Window.stepSalt seed j) fun _ => src.tr pre
    steps := steps.push <| ts.successes[idx]?.bind fun (l, s) =>
      if hash s == hash step.nextState then some l.picks else none
  let failingStep ← match w.violation, w.path.failingStep with
    | some (.assertionFailure e), some step => do
      let ts ← Window.salted (Window.stepSalt seed w.path.steps.size) fun _ => src.tr w.path.lastState
      pure <| (ts.failures.find? (·.error == e)).bind fun f =>
        if hash f.state == hash step.nextState then some f.label.picks else none
    | _, _ => pure none
  return { initialState, steps, failingStep }

/-- A random seed for a run whose configuration names none. -/
def freshSeed : IO Nat := do
  let bytes ← IO.getRandomBytes 8
  let n := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0
  return n % (2 ^ 62) + 1

private def countsJson (names : List Name) (m : Std.HashMap Name Nat) : Json :=
  Json.mkObj (names.map fun n => (n.toString, toJson (m.getD n 0)))

/-- Steps taken per action and observed class: `{action: {class: count}}`. -/
private def classesJson (names : List Name) (m : Std.HashMap (Name × Name) Nat) : Json :=
  let sorted := m.toArray.qsort fun ((_, a), _) ((_, b), _) => Name.quickLt a b
  Json.mkObj (names.map fun n => (n.toString, Json.mkObj (sorted.toList.filterMap fun ((act, cls), count) =>
    if act == n then some (cls.toString, toJson count) else none)))

/-- Random walks of the wrapped, budgeted concrete system until a violation, the
time limit (or the earlier `deadline`, an `IO.monoMsNow`) or the trace limit.
`seed` replaces a fresh seed when `cfg.seed` is 0. `edge` names the checks a
step from one state, by a label, to the next fails. It is read on every step
out of each visited state, taken or not: the first that fails one ends the run
(`step_failure`), with the trace to that state and the step as its failing step. -/
@[noinline, nospecialize]
def simulate {ρ σ κ η α κa : Type} [Hashable σ] [Display ρ] [Display σ] [Display κ]
    [Display α] [Display κa]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) (instanceId : Nat) (cancelToken : IO.CancelToken)
    (deadline : Option Nat := none) (seed : Option Nat := none)
    (workers : Nat := 1) (workerIndex : Nat := 0) (limitFile : String := "") (captureWalks : Bool := false)
    (seenFile : String := "") (coverageStallMs : Nat := 0) (coverageFile : String := "")
    (stopFile : String := "") (edge : Option (σ → κ → σ → List Name) := none)
    (diagnose : Option (Json → ViolationKind → Trace ρ σ κ → TracePicks → Json) := none)
    (ambiguous : σ → Bool := fun _ => false) : IO Json := do
  let workers := max 1 workers
  Window.resetUsage
  let seed ← if cfg.seed != 0 then pure cfg.seed else match seed with
    | some s => pure s
    | none => freshSeed
  let maxSteps := if cfg.maxDepth == 0 then cfg.maxSteps else min cfg.maxSteps cfg.maxDepth
  let budget : Budget := { limits := cfg.actionLimits }
  let wrapped := wrapClassed c a project equal cfg
  let params := budget.params (c.kind ·.1) wrapped (innerParams c [])
  let th := c.th
  let sys := restrictSystemByStateConstraints (budget.system (c.kind ·.1) wrapped) params th
  let inits := sys.initStates
  let cov ← IO.mkRef ({} : Coverage)
  -- A worker of a parallel run only records what it saw: its parent replays
  -- the stall rule over all workers in walk order (`Native.parallelWalks`).
  let seen ← if cfg.stallSteps != 0 && seenFile.isEmpty then some <$> IO.mkRef ({} : Seen) else pure none
  let sight ← if seenFile.isEmpty then pure none else some <$> IO.mkRef ({} : Sightings)
  let start ← IO.monoMsNow
  cov.modify ({ · with lastNew := start })
  let stalledNow : IO (Option Json) := do
    return (← cov.get).stall coverageStallMs (← IO.monoMsNow) c.names.length
  let limit := if cfg.timeLimit == 0 then none else some (start + cfg.timeLimit * 1000)
  let deadline := match limit, deadline with
    | some d, some e => some (min d e)
    | d, e => d <|> e
  let mut histogram := depthHistogramFor maxSteps
  let mut checkpoints : Array Json := #[]
  let mut tracesRun := 0
  let mut ambiguousSteps := 0
  let mut outcome : Json := Json.null
  if inits.isEmpty then
    outcome := Json.mkObj [("result", "no_violation_found"),
      ("termination_reason", Json.mkObj [("kind", "no_initial_states")])]
  while outcome.isNull do
    let walkIndex := workerIndex + tracesRun * workers
    if cfg.numTraces != 0 && walkIndex >= cfg.numTraces then
      outcome := Json.mkObj [("result", "no_violation_found"),
        ("termination_reason", Json.mkObj [("kind", "trace_limit")])]
      break
    unless limitFile.isEmpty do
      let limit ← try pure (← IO.FS.readFile limitFile).trimAscii.toNat? catch _ => pure none
      if let some limit := limit then
        if walkIndex > limit then
          outcome := Json.mkObj [("result", "no_violation_found"),
            ("termination_reason", Json.mkObj [("kind", "earlier_violation")])]
          break
    if ← shouldStop cancelToken instanceId then
      outcome := Json.mkObj [("result", "cancelled")]
      break
    -- A worker of a parallel run stops when its parent saw the coverage of
    -- all workers stall (`Native.parallelWalks`), which fills in the reason.
    if !stopFile.isEmpty && (← System.FilePath.pathExists stopFile) then
      outcome := Json.mkObj [("result", "no_violation_found"),
        ("termination_reason", Json.mkObj [("kind", "coverage_stall")])]
      break
    if let some reason ← stalledNow then
      outcome := Json.mkObj [("result", "no_violation_found"), ("termination_reason", reason)]
      break
    let w ← walk sys params th c.kind inits (walkSeed seed walkIndex) maxSteps deadline cancelToken cov seen
      sight walkIndex coverageStallMs coverageFile edge
    let w := w.unclass
    ambiguousSteps := ambiguousSteps + (w.path.steps.filter (fun s => ambiguous s.nextState.state)).size
    if w.stalled then
      let reason := (← stalledNow).getD (Json.mkObj [("kind", "coverage_stall")])
      outcome := Json.mkObj [("result", "no_violation_found"), ("termination_reason", reason)]
      break
    if w.timedOut then
      outcome := Json.mkObj [("result", "no_violation_found"),
        ("termination_reason", Json.mkObj [("kind", "time_limit")])]
      break
    -- A walk cut short by cancellation or a stall is not counted (its coverage is).
    if w.cancelled then
      outcome := Json.mkObj [("result", "cancelled")]
      break
    if let some ref := sight then ref.modify fun s => { s with lengths := s.lengths.push (walkIndex, w.path.steps.size) }
    let ex := budget.exhausted w.path.lastState
    unless ex.isEmpty do
      cov.modify fun c => { c with exhausted := c.exhausted ++ ex.filter (!c.exhausted.contains ·) }
    histogram := histogram.record (w.path.steps.size + if w.path.failingStep.isSome then 1 else 0)
    tracesRun := tracesRun + 1
    if captureWalks then
      let snapshot ← cov.get
      checkpoints := checkpoints.push (Json.mkObj [
        ("index", toJson walkIndex), ("traces_run", toJson tracesRun),
        ("ambiguous_steps", toJson ambiguousSteps),
        ("depth_histogram", Json.mkObj [("bucket_width", toJson histogram.bucketWidth),
          ("counts", toJson histogram.counts)]),
        ("action_coverage", countsJson c.names snapshot.taken),
        ("transitions_checked", countsJson c.names snapshot.checked),
        ("transition_classes", classesJson c.names snapshot.classes),
        ("search_scope", (searchScope c cfg [maxSteps]).setObjVal! "reachedActionLimits"
          (toJson (snapshot.exhausted.toArray.qsort Name.quickLt)))])
    if let some kind := w.violation then
      setViolationFound instanceId
      let src := (budget.pickSource c.kind (wrapPicks c a project equal cfg)).restrictByStateConstraints params th
      let picks ← picksOf src w (walkSeed seed walkIndex)
      outcome := ((diagnose.getD (violationJson c a project cfg)) Json.null kind (Trace.unbudget w.path) picks).setObjVal!
        "trace_index" (toJson walkIndex)
    else if !w.edge.isEmpty then
      setViolationFound instanceId
      let src := (budget.pickSource c.kind (wrapPicks c a project equal cfg)).restrictByStateConstraints params th
      outcome := Json.mkObj [("result", "found_violation"),
        ("violation", Json.mkObj [("kind", "step_failure"), ("violates", toJson w.edge)]),
        ("trace", (Trace.unbudget w.path).toJsonWithPicks (← picksOf src w (walkSeed seed walkIndex))),
        ("trace_index", toJson walkIndex)]
    if outcome.isNull && seenFile.isEmpty then
      if let some ref := seen then
        let now ← ref.get
        if !now.overflow && stalled cfg.stallSteps now.steps now.lastNew then
          outcome := Json.mkObj [("result", "no_violation_found"),
            ("termination_reason", stalledJson now.hashes.size now.steps now.lastNew)]
  let elapsed := (← IO.monoMsNow) - start
  let cov ← cov.get
  let scope := (searchScope c cfg [maxSteps]).setObjVal! "reachedActionLimits" (toJson (cov.exhausted.toArray.qsort Name.quickLt))
  if captureWalks then outcome := outcome.setObjVal! "walk_checkpoints" (toJson checkpoints)
  if let some ref := sight then
    let now ← ref.get
    now.write seenFile
    if now.overflow then outcome := outcome.setObjVal! "distinct_states_capped" (toJson true)
  if let some ref := seen then
    let now ← ref.get
    outcome := (outcome.setObjVal! "steps" (toJson now.steps)).setObjVal! "distinct_states"
      (toJson (if now.overflow then stallStateCap else now.hashes.size))
    if now.overflow then outcome := outcome.setObjVal! "distinct_states_capped" (toJson true)
  -- What the stall rule counted as distinct states, and what the evidence is.
  outcome := outcome.setObjVal! "distinct_states_by" (if c.window.isNone then "concrete_state" else "window_values")
  outcome := outcome.setObjVal! "sampled_windows" (← Window.usedJson)
  return [("mode", Json.str "simulate"), ("seed", toJson seed), ("traces_run", toJson tracesRun),
      ("workers", toJson workers), ("ambiguous_steps", toJson ambiguousSteps),
      ("elapsed_ms", toJson elapsed), ("max_steps", toJson maxSteps),
      ("depth_histogram", Json.mkObj [("bucket_width", toJson histogram.bucketWidth),
        ("counts", toJson histogram.counts)]),
      ("action_coverage", countsJson c.names cov.taken),
      ("transitions_checked", countsJson c.names cov.checked),
      ("transition_classes", classesJson c.names cov.classes),
      ("search_scope", scope)].foldl (fun j (k, v) => j.setObjVal! k v) outcome

end Veil.ModelChecker.Refinement
