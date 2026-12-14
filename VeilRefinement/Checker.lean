import VeilRefinement.Budget
import VeilRefinement.Window

/-! Functional forward simulation over concrete states only. Every successful
concrete step whose projection no permitted abstract step matches becomes an
assertion failure with the reserved exception zero, so Veil's own searches find,
budget and recover refinement violations. Abstract equality is decidable
equality, never fingerprint comparison. -/

namespace Veil.ModelChecker.Refinement
open Lean Veil.ModelChecker Veil.ModelChecker.Concrete

inductive ActionMatch where
  | any
  | stutter
  | action (name : Name)
  /-- A step of abstract action `name`, or a step that leaves the projection unchanged. -/
  | actionOrStutter (name : Name)
  deriving Repr, BEq, Inhabited

/-- The abstract action a match names, if it names one. -/
def ActionMatch.named? : ActionMatch → Option Name
  | .action n | .actionOrStutter n => some n
  | _ => none

def ActionMatch.allowsStutter : ActionMatch → Bool
  | .action _ => false
  | _ => true

/-- One step of an observation path: its action, the values of its parameters
by name (`args`), and, where those leave more than one transition, the values
of fields of the state it leads to (`post`). Values are compared as a trace
shows them (`Display`). -/
structure PathStep where
  /-- The action (`action` is a keyword of Veil's syntax). -/
  act : Name
  args : Json := .null
  post : Json := .null
  deriving Inhabited, BEq

/-- An execution an author names, replayed before the search: the values of
fields of its initial state, and its steps. Each must select exactly one
state: nothing is searched. -/
structure ObservationPath where
  name : String
  initial : Json := .null
  steps : List PathStep
  deriving Inhabited, BEq

inductive Mode where
  /-- Exhaustive breadth-first search of the budgeted state space. -/
  | bfs
  /-- Seeded random walks under a total wall-clock budget. -/
  | simulate
  deriving Repr, BEq, Inhabited

structure Config where
  actionLimits : List (Name × Nat) := []
  actionMap : List (Name × ActionMatch) := []
  observationPaths : List ObservationPath := []
  /-- Bound on the length of every path; 0 means unbounded. -/
  maxDepth : Nat := 0
  mode : Mode := .bfs
  /-- `simulate`: total wall-clock budget in seconds; 0 means no time limit. -/
  timeLimit : Nat := 60
  /-- `simulate`: number of walks; 0 means stop only on the time limit. -/
  numTraces : Nat := 0
  /-- `simulate`: steps per walk. -/
  maxSteps : Nat := 100
  /-- `simulate`: walk `i` uses generator seed `walkSeed seed i` (a SplitMix64
  stream, so walks and nearby seeds are independent); 0 picks a fresh seed. -/
  seed : Nat := 0
  /-- `simulate`: stop once this many steps, and at least as many as it took
  to find every distinct state seen so far, found no new one (`no_new_states`);
  0 never stops for that. Past `stallStateCap` distinct states the rule is off. -/
  stallSteps : Nat := 1048576
  /-- `bfs`: also report, as `layers`, when the search was first seen past each
  depth and how many distinct states it had found by then: what a cost
  estimate extrapolates (`inveil probe`), never evidence. Sampled from the
  search's progress, so as coarse as its updates. -/
  probeLayers : Bool := false
  /-- Maximum distinct candidates during relational counterexample confirmation. -/
  relationCap : Nat := 4096
  deriving Inhabited

/-- How one run of a check is driven, as opposed to what it checks (`Config`):
who may stop it, when its walks must end, and how often its search looks up.
`#check_refinement` fills it in; a bare `NAME.check cfg` runs with the defaults. -/
structure Execution where
  /-- The run's progress instance and the token that cancels it, allocated by
  the caller (`allocProgressInstance`) so that it can stop this run and no other;
  `none`: the run allocates its own. -/
  progress : Option (Nat × IO.CancelToken) := none
  /-- Stop the run at this `IO.monoMsNow`: walks end there if their time
  limit has not ended them before; the initial-state obligation and a
  breadth-first search stop there and report how far they got
  (`budget_exhausted`). -/
  deadline : Option Nat := none
  /-- `simulate`: the seed when `seed` is 0, instead of a fresh one, so that two
  runs of one check (interpreted and compiled) walk the same walks. -/
  seed : Option Nat := none
  /-- `bfs`: how often, in ms, the search polls its cancel token (Veil's own
  `findReachable` polls every 60 s). -/
  pollMs : Nat := 1000
  /-- Native search workers; interpreted execution retains one worker. -/
  workers : Nat := 1
  native : Bool := false
  workerIndex : Nat := 0
  /-- Native walk workers stop beyond the earliest candidate violation. -/
  walkLimitFile : String := ""
  /-- Keep bounded cumulative checkpoints for native walk batch merging. -/
  captureWalks : Bool := false
  /-- `simulate`, a native walk worker: write the hashes of the distinct states
  it saw here, for its parent to decide the stall rule over all workers
  (`Native.parallelWalks`), instead of deciding it alone. -/
  seenFile : String := ""
  /-- Validate the original configuration before a native walk parent splits it. -/
  preflightOnly : Bool := false
  /-- Instead of a search: replay this recorded trace and read the refinement
  obligation along it (`Replay.refinement`). -/
  replay : Option Json := none
  /-- Instead of a search: realise this abstract trace in the concrete instance
  (`Replay.realise`), until this `IO.monoMsNow` (0: no limit). -/
  realise : Option (Json × Nat) := none
  /-- A native walk worker: its parent checked the shared obligations of this
  configuration (`preflightOnly`), so it skips them. -/
  skipPreflight : Bool := false
  /-- A file the run writes what it is doing to, for the caller to read
  (`refinement.searchStartedFile`); empty: none. -/
  phaseFile : String := ""
  /-- `simulate`: stop once no action, and no (action, observed class) pair,
  was taken for the first time in this many ms (`coverage_stall`); 0: never
  (`refinement.coverageStallMs`). -/
  coverageStallMs : Nat := 0
  /-- `simulate`, a native walk worker: write the (action, observed class)
  pairs it took here whenever they grow, for its parent to decide the coverage
  stall over all workers (`Native.parallelWalks`). -/
  coverageFile : String := ""
  /-- `simulate`, a native walk worker: stop before the next walk once this
  file exists (its parent saw the coverage stall). -/
  stopFile : String := ""

/-- A havoc of a function over a windowed type (`f X := *`, a pick of type
`α → β`) in a windowed model, as the executable instance found it. -/
structure HavocPick where
  /-- The action, or `initializer`. -/
  inAction : Name
  /-- The pick's name: the havocked field, `·` for each index it ranges over. -/
  target : String
  typeText : String
  /-- How many candidates it takes: the functions over the window
  (`Window.Card`), or the length of the executable setup's list. -/
  count : Unit → Nat
  /-- Whether the executable setup gives its candidates (a
  `MultiExtractor.PartialCandidates` instance): a restriction, reported. -/
  supplied : Bool

/-- One finite instantiation of a generated model. -/
structure Model (ρ σ κ : Type) where
  th : ρ
  system : System ρ σ κ th
  /-- The same system with the picks of each transition logged. -/
  pickSource : PickSource σ κ
  params : SearchParameters ρ σ
  kind : κ → Name
  names : List Name
  description : String
  /-- The instance's theory, as written in the check. -/
  theoryDescription : String := ""
  /-- The module's `safety` clauses, its property (`Replay.realise`'s goal). -/
  properties : List (SafetyProperty ρ σ) := []
  /-- The fields the explicit-state checker cannot tell apart
  (`FiniteFields.closureFields`): with any, the model runs windowed (`window`),
  as it does when it picks or quantifies over `Int`, `Nat` or a list, or its
  instance gives a sort such a type. -/
  hybridFields : List Name := []
  /-- A windowed model's window (`VeilRefinement.Window`): with one, the check
  runs inside it (`Window.useBounds`). -/
  window : Option Window.Bounds := none
  /-- What a windowed model's results say of how it ran: the fields compared
  over the window, and each relativized clause, exact or approximate. -/
  windowInfo : Json := .null
  /-- A windowed model's theory assumptions, evaluated over the window once
  before its check runs (`Window.Bounds.forAssumptions`), not by the search. -/
  windowAssumptions : List (TheoryProperty ρ) := []
  /-- A windowed model's havocs of functions (`HavocPick`): a check whose
  havocs in one action would take more than `Window.Bounds.havocCap`
  candidates together refuses to run (`windowHavocsTooLarge`). -/
  windowHavocs : List HavocPick := []

/-- `sys` with the steps `allowed` refuses (a windowed model's steps that
write outside its window or make a value outside it) disabled, each counted
against its action (`Window.noteDisabled`), taken from the state flattened
against its base (`flatten base st`, `Window.flat1` …, `Window.baseOf`): a
state's fields are then at most one write over a table of their values and
the base's fields, whatever the path that reached it, and are flattened once
per state the search expands, not per successor. Each successor kept has the
same base (`Window.noteBase`, by its hash `key`). -/
def windowRestrict {ρ σ κ : Type} {th₀ : ρ} [Inhabited σ] (kind : κ → Name) (allowed : σ → σ → Bool)
    (key : σ → UInt64) (flatten : σ → σ → σ) (sys : System ρ σ κ th₀) : System ρ σ κ th₀ :=
  { sys with
    tr := fun th st =>
      let base := Window.baseOf (key st) st
      let st := flatten base st
      let ts := sys.tr th st
      { ts with successes := ts.successes.filter fun (l, post) =>
          (allowed st post && Window.noteBase (key post) base) || Window.noteDisabled (kind l) } }

/-- The same restriction of a pick source, uncounted, so that its transitions
stay in the positions of the system's, from the same flattened states. -/
def windowRestrictPicks {σ κ : Type} [Inhabited σ] (allowed : σ → σ → Bool) (key : σ → UInt64)
    (flatten : σ → σ → σ) (src : PickSource σ κ) : PickSource σ κ :=
  { src with
    tr := fun st =>
      let base := Window.baseOf (key st) st
      let st := flatten base st
      let ts := src.tr st
      { ts with successes := ts.successes.filter fun (_, post) => allowed st post && Window.noteBase (key post) base } }

/-- One havoc as a windowed check reports it, with its count. -/
def HavocPick.json (h : HavocPick) (count : Nat) : Json :=
  Json.mkObj [("action", toJson h.inAction.toString), ("pick", toJson h.target), ("type", toJson h.typeText),
    ("candidates", toJson count),
    ("from", if h.supplied then "the executable setup's candidate list: a restriction of the havoc"
      else "every function over the window")]

/-- The actions of a windowed model whose havocs of functions would take more
than its window's `havocCap` candidates together, each with its havocs and
their counts; computed from the counts alone, before anything is built. -/
def windowHavocsTooLarge (c : Model ρ σ κ) (cap : Nat) : List (Name × Nat × List (HavocPick × Nat)) :=
  let counted := c.windowHavocs.map fun h => (h, h.count ())
  let acts := counted.foldl (fun acc (h, _) => if acc.contains h.inAction then acc else acc ++ [h.inAction]) []
  acts.filterMap fun act =>
    let picks := counted.filter (·.1.inAction == act)
    let total := picks.foldl (fun acc (_, n) => Window.satMul acc n) 1
    if total > cap then some (act, total, picks) else none

/-- The refusal of a check whose havocs are too large (`windowHavocsTooLarge`). -/
def windowHavocError (over : List (Name × Nat × List (HavocPick × Nat))) (cap : Nat) : Json :=
  let count := fun (n : Nat) => if n ≥ Window.cardLimit then "more than 2^64" else toString n
  let describe := fun ((act, total, picks) : Name × Nat × List (HavocPick × Nat)) =>
    s!"{act}: " ++ ", ".intercalate (picks.map fun (h, n) =>
      s!"`{h.target} := *` of type {h.typeText}, {count n} candidates") ++ s!" ({count total} together)"
  Json.mkObj [("error", toJson (s!"window_havoc_too_large: a windowed check takes, for a havoc of a function \
      (`f X := *`), every function over the window, and these would take more than the cap of {cap} \
      candidates together: " ++ "; ".intercalate (over.map describe) ++ ". Nothing was built. Give each such \
      havoc's type candidate functions in the executable setup: \
      `instance : MultiExtractor.PartialCandidates (fun (_ : T) => True) := ⟨fun _ => [...], fun _ _ => trivial⟩` \
      for its type `T`, listing the functions the check should start from (they should satisfy the `assume`s \
      that follow the havoc; every havoc of type `T` takes them, and the result reports them as a restriction); \
      or make the havoc's values deterministic, or raise the cap \
      (`instance : Veil.ModelChecker.Refinement.Window.Config := { havocCap := some N }`) if that many is \
      affordable. Walks build the same candidates and do not avoid this.")),
    ("error_kind", "window_havoc_too_large"), ("havoc_cap", toJson cap),
    ("havocs", toJson (over.map fun (act, total, picks) => Json.mkObj [("action", toJson act.toString),
      ("candidates_together", toJson total), ("picks", toJson (picks.map fun ((h, n) : HavocPick × Nat) => h.json n))]))]

/-- The windowed model's assumptions that fail on its instance, evaluated over
the window (`Bounds.forAssumptions`); the check's window is in use after it. -/
def windowedAssumptionsFailing (c : Model ρ σ κ) : IO (List Name) := do
  let some bounds := c.window | return []
  Window.useBounds bounds.forAssumptions
  let failed := ({ c.params with assumptions := c.windowAssumptions } : SearchParameters ρ σ).violatedAssumptions c.th
  Window.useBounds bounds
  return failed

/-- What a windowed check's result says of how it ran (`VeilRefinement.Window`):
its evidence, its window, the steps it disabled, the fields it compared over the
window and its relativized clauses, each exact or approximate. -/
def windowedJson (c : Model ρ σ κ) (bfs exhaustive : Bool) : IO Json := do
  let some bounds := c.window | return .null
  let evidence := if bfs then
      (if exhaustive then "windowed: exhaustive within the window" else "windowed: a search within the window that did not finish")
    else "windowed: sampled walks within the window"
  return Json.mkObj [("evidence", toJson evidence), ("window", bounds.toJson true),
    ("disabled_steps", ← Window.disabledJson c.names),
    ("disabled_steps_note", "steps that wrote a field just outside the window or made a value outside it; \
      a step disabled for that is behaviour the window cut"),
    ("assumptions", Json.mkObj [("checked", toJson (c.windowAssumptions.map (·.name))),
      ("result", "hold over the window"), ("list_length", toJson bounds.forAssumptions.listLength)]),
    ("fields", toJson c.hybridFields), ("compared_on_window", c.windowInfo.getObjValD "compared_on_window"),
    ("windowed_sorts", c.windowInfo.getObjValD "windowed_sorts"),
    ("havocs", toJson (c.windowHavocs.map fun h => h.json (h.count ()))),
    ("not_compared", c.windowInfo.getObjValD "not_compared"), ("clauses", c.windowInfo.getObjValD "clauses"),
    ("clauses_note", "a quantifier over Int, Nat or a list was evaluated over the window: exact on the explored \
      states when no step left the window, the window holds a point every field it reads has its default at \
      (not checked), and it uses the bound variable only to read a field or compare it by equality; otherwise \
      approximate")]

def policy (cfg : Config) (name : Name) : ActionMatch :=
  (cfg.actionMap.lookup name).getD .any

def allows (p : ActionMatch) (name : Name) : Bool :=
  match p with
  | .any => true
  | .stutter => false
  | .action n | .actionOrStutter n => n == name

/-- The name a walk's coverage gives a step the map observed as a stutter. -/
def stutterClass : Name := `stutter

/-- The name a walk's coverage gives a step of abstract action `name` that
left the abstract state as it was. -/
def unchangedClass (name : Name) : Name := name.str "unchanged"

/-- How the map observed a step: `stutterClass`, or the abstract action of the
first permitted successor equal to its projection (`unchangedClass` of it when
the projection did not change); `none` when nothing matches. `.action`
requires a successful action even for equal projections. -/
@[inline] def matchClass (abstractSuccessors : Thunk (List (κa × α))) (abstractKind : κa → Name)
    (p : ActionMatch) (pre post : α) (equal : α → α → Bool) : Option Name :=
  if equal pre post then
    if p.allowsStutter then some stutterClass
    else (abstractSuccessors.get.find? fun (l, s) => allows p (abstractKind l) && equal s post).map
      (unchangedClass <| abstractKind ·.1)
  else (abstractSuccessors.get.find? fun (l, s) => allows p (abstractKind l) && equal s post).map
    (abstractKind ·.1)

def stepMatches (abstractSuccessors : Thunk (List (κa × α))) (abstractKind : κa → Name)
    (p : ActionMatch) (pre post : α) (equal : α → α → Bool) : Bool :=
  (matchClass abstractSuccessors abstractKind p pre post equal).isSome

private def encodeException (n : Int) : Int := if n >= 0 then n + 1 else n
def decodeException (n : Int) : Int := if n > 0 then n - 1 else n

/-- Turn the unmatched successes out of `pre` into failures with exception zero,
in order, ahead of the concrete assertion failures. -/
@[inline] def checkTransitions (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) (kind : l → Name) (pre : σ) (ts : Transitions l Int σ) : Transitions l Int σ :=
  let before := project pre
  let successors : Thunk (List (κa × α)) := Thunk.mk fun _ => (a.system.tr a.th before).successes
  let (ok, bad) := ts.successes.partition fun (label, post) =>
    stepMatches successors a.kind (policy cfg (kind label)) before (project post) equal
  { successes := ok
    failures := bad.map (fun (label, post) => { label, error := 0, state := post }) ++
      ts.failures.map fun f => { f with error := encodeException f.error } }

def wrap (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) : System ρ σ κ c.th where
  initStates := c.system.initStates
  tr := fun th pre => checkTransitions a project equal cfg c.kind pre (c.system.tr th pre)

/-- `checkTransitions`, each label paired with how the map observed its step
(`matchClass`; anonymous for a failure): what a walk's coverage counts, taken
from the search for a match that the check makes anyway. -/
@[inline] def checkTransitionsClassed (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) (kind : l → Name) (pre : σ) (ts : Transitions l Int σ) : Transitions (l × Name) Int σ :=
  let before := project pre
  let successors : Thunk (List (κa × α)) := Thunk.mk fun _ => (a.system.tr a.th before).successes
  let classed := ts.successes.map fun (label, post) =>
    (label, post, matchClass successors a.kind (policy cfg (kind label)) before (project post) equal)
  { successes := classed.filterMap fun (label, post, cls) => cls.map fun cls => ((label, cls), post)
    failures := (classed.filterMap fun (label, post, cls) =>
        if cls.isNone then some { label := (label, Name.anonymous), error := 0, state := post } else none) ++
      ts.failures.map fun f => { label := (f.label, Name.anonymous), error := encodeException f.error, state := f.state } }

/-- `wrap`, with each label paired with how the map observed its step. -/
def wrapClassed (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) : System ρ σ (κ × Name) c.th where
  initStates := c.system.initStates
  tr := fun th pre => checkTransitionsClassed a project equal cfg c.kind pre (c.system.tr th pre)

def wrapPicks (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) : PickSource σ κ where
  initStates := c.pickSource.initStates
  tr := fun pre => checkTransitions a project equal cfg (fun l => c.kind l.label) pre (c.pickSource.tr pre)

/-- Deadlock policy: a state with a successful, admissible concrete step is not a
deadlock, even when the wrapper turned every such step into a failure. `first`
conditions are checked before any violation of the state being expanded. -/
def innerParams (c : Model ρ σ κ) (first : List EarlyTerminationCondition) : SearchParameters ρ σ :=
  let terminating : SafetyProperty ρ σ := {
    name := c.params.terminating.name
    property := fun th st => c.params.terminating.holdsOn th st ||
      (c.system.tr th st).successes.any fun (_, post) => c.params.satisfiesConstraints th post
    decidable := fun _ _ => inferInstance }
  { c.params with terminating, earlyTerminationConditions :=
      first ++ [.foundViolatingState, .assertionFailed, .deadlockOccurred] ++
      c.params.earlyTerminationConditions }

/-- The bounds ``cfg`` holds as the run evaluated them: what a bound check's
caller compares with its criterion (`inveil.abstraction_criterion.bound_problem`),
since agent-written Lean in the same file could change how the generated
Config term elaborates. -/
def Config.boundsJson (cfg : Config) : Json :=
  Json.mkObj [("mode", match cfg.mode with | .bfs => "bfs" | .simulate => "simulate"),
    ("maxDepth", toJson cfg.maxDepth), ("numTraces", toJson cfg.numTraces),
    ("maxSteps", toJson cfg.maxSteps), ("stallSteps", toJson cfg.stallSteps)]

/-- The abstract action the map names for each concrete action that has one
(`.action`, `.actionOrStutter`): what a step of it must be observed as
(`matchClass`) to count as that action taking place. -/
def Config.namedTargets (cfg : Config) : Json :=
  Json.mkObj (cfg.actionMap.filterMap fun (name, p) => p.named?.map fun target => (name.toString, toJson target))

def searchScope (c : Model ρ σ κ) (cfg : Config) (depthLimits : List Nat) : Json :=
  Json.mkObj [("finiteInstantiation", toJson c.description),
    ("config", cfg.boundsJson),
    ("namedTargets", cfg.namedTargets),
    ("actionLimits", toJson cfg.actionLimits),
    ("depthLimits", toJson depthLimits),
    ("stateConstraints", toJson (c.params.stateConstraints.map (·.name)))]

def configError (cfg : Config) (concreteNames abstractNames : List Name) : Option String := Id.run do
  let mut seen := []
  for (name, _) in cfg.actionLimits do
    if !concreteNames.contains name then return some s!"Unknown concrete action in actionLimits: {name}"
    if seen.contains name then return some s!"Duplicate action limit: {name}"
    seen := name :: seen
  seen := []
  for (name, target) in cfg.actionMap do
    if !concreteNames.contains name then return some s!"Unknown concrete action in actionMap: {name}"
    if seen.contains name then return some s!"Duplicate action mapping: {name}"
    seen := name :: seen
    if let some target := target.named? then
      if !abstractNames.contains target then return some s!"Unknown abstract action: {target}"
  for path in cfg.observationPaths do
    if path.steps.isEmpty then return some s!"Empty observation path: {path.name}"
    unless path.initial.isNull || path.initial.getObj?.isOk do
      return some s!"Observation path {path.name}: `initial` gives state fields by name"
    for step in path.steps do
      if !concreteNames.contains step.act then
        return some s!"Unknown concrete action in observation path {path.name}: {step.act}"
      unless (step.args.isNull || step.args.getObj?.isOk) && (step.post.isNull || step.post.getObj?.isOk) do
        return some s!"Observation path {path.name}: `args` and `post` of {step.act} give values by name"
  if cfg.mode == .simulate && cfg.timeLimit == 0 && cfg.numTraces == 0 then
    return some "Simulation needs a time limit or a number of traces"
  return none

/-- The entries of an object, none for anything else (`null`: nothing fixed). -/
def namedValues (j : Json) : List (String × Json) :=
  match j with
  | .obj entries => entries.toList
  | _ => []

/-- Whether the state shows each of `fields` with that value. -/
def hasFields [Display σ] (fields : List (String × Json)) (s : σ) : Bool :=
  fields.isEmpty ||
    let shown := (ValueDisplay.fields? (Display.display s)).getD #[]
    fields.all fun (name, value) => shown.any fun (n, v) => n == name && v == value

/-- Whether the label shows each of `args` as the value of that parameter. -/
def hasArgs [Display κ] (args : List (String × Json)) (label : κ) : Bool :=
  args.isEmpty ||
    let shown := ((ValueDisplay.ctor? (Display.display label)).map (·.2.2)).getD #[]
    args.all fun (name, value) => shown.any fun (n, v) => n == some name && v == value

/-- The most states or transitions a failed path lists. -/
def maxListed : Nat := 8

/-- The names of the fields that differ between some two of `states`. -/
def differingFields [Display σ] (states : List σ) : List String :=
  let shown := states.map fun s => ((ValueDisplay.fields? (Display.display s)).getD #[]).toList
  match shown with
  | [] => []
  | first :: rest => (first.filter fun (name, value) =>
      rest.any fun other => (other.lookup name) != some value).map (·.1)

/-- Why a path stopped: its step (0 for the initial state too), the reason, and
what could have been named there. -/
structure PathFailure where
  step : Nat
  reason : String
  details : List (String × Json) := []

/-- The initial state `path` names: the one initial state, among those the
constraints allow, that shows the fields `path.initial` gives. -/
def pathInitial [Display σ] (path : ObservationPath) (initial : List σ) : Except PathFailure σ :=
  let fields := namedValues path.initial
  let found := (initial.filter (hasFields fields)).foldl (init := ([] : List σ)) fun out s =>
    if out.any (Display.display · == Display.display s) then out else out ++ [s]
  match found with
  | [s] => .ok s
  | [] => .error ⟨0, "no initial state has the fields `initial` gives",
      [("initial_states", toJson initial.length), ("differing_fields", toJson (differingFields initial))]⟩
  | several => .error ⟨0, s!"{several.length} initial states have the fields `initial` gives: give more",
      [("differing_fields", toJson (differingFields several))]⟩

/-- The transition `step` names from `current`: the one successful,
constraint-satisfying transition of its action with its `args` whose state
shows its `post`. Transitions to one state with one label are one. -/
def pathTransition [Display σ] [Display κ] (c : Model ρ σ κ) (index : Nat) (step : PathStep) (current : σ) :
    Except PathFailure (κ × σ) :=
  let ofAction := (c.system.tr c.th current).successes.filter fun (label, post) =>
    c.kind label == step.act && c.params.satisfiesConstraints c.th post
  let labels (ts : List (κ × σ)) : Json :=
    toJson ((ts.map (Display.display ·.1)).eraseDups.take maxListed)
  let byArgs := ofAction.filter (hasArgs (namedValues step.args) ·.1)
  let found := (byArgs.filter (hasFields (namedValues step.post) ·.2)).foldl (init := ([] : List (κ × σ)))
    fun out (label, post) =>
      if out.any fun (l, s) => Display.display l == Display.display label && Display.display s == Display.display post
      then out else out ++ [(label, post)]
  match found with
  | [t] => .ok t
  | [] =>
    let enabled := c.names.filterMap fun name =>
      let n := ((c.system.tr c.th current).successes.filter fun (label, post) =>
        c.kind label == name && c.params.satisfiesConstraints c.th post).length
      if n == 0 then none else some (name.toString, toJson n)
    let reason := if ofAction.isEmpty then s!"`{step.act}` has no transition from the state reached"
      else if byArgs.isEmpty then s!"no `{step.act}` transition from the state reached has these `args`"
      else s!"no `{step.act}` transition with these `args` leads to a state with these `post` fields"
    .error ⟨index, reason, [("transitions", labels (if byArgs.isEmpty then ofAction else byArgs)),
      ("enabled", Json.mkObj enabled)]⟩
  | several =>
    let reason := s!"{several.length} `{step.act}` transitions from the state reached fit this step: " ++
      "give the remaining `args`, or `post` fields that tell their states apart"
    .error ⟨index, reason, [("transitions", labels several),
      ("differing_fields", toJson (differingFields (several.map (·.2))))]⟩

/-- A replayed path: how the map observed each of its steps (`matchClass`). -/
abbrev PathClasses := List (Name × Name)

def pathClassesJson (name : String) (classes : PathClasses) : Json :=
  Json.mkObj [("path", toJson name), ("steps", toJson (classes.map fun (act, cls) =>
    Json.mkObj [("action", toJson act), ("class", toJson cls)]))]

def PathFailure.json (f : PathFailure) (path : ObservationPath) : List (String × Json) :=
  [("path", toJson path.name), ("step", toJson f.step), ("reason", toJson f.reason)] ++ f.details

/-- Replay one execution an author names. Every step must be the one
transition it names, and a step the map permits; the result says how the map
observed each (`matchClass`). -/
def checkObservationPath [Display σ] [Display κ] (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α)
    (equal : α → α → Bool) (cfg : Config) (path : ObservationPath) (initial : List σ) :
    Except PathFailure PathClasses := do
  let mut current ← pathInitial path initial
  let mut classes := []
  for (step, index) in path.steps.zipIdx do
    let (_, post) ← pathTransition c index step current
    let before := project current
    let after := project post
    let successors := Thunk.mk fun _ => (a.system.tr a.th before).successes
    let some cls := matchClass successors a.kind (policy cfg step.act) before after equal
      | throw ⟨index, "no permitted abstract step matches the projection", []⟩
    classes := classes ++ [(step.act, cls)]
    current := post
  return classes

/-- Tell the caller what the run is doing (`Execution.phaseFile`). The file is
replaced whole, so a reader never sees half of it; a failed write is no reason
to stop the check. -/
def writePhase (path phase : String) : IO Unit := do
  unless path.isEmpty do
    try
      IO.FS.writeFile (path ++ ".tmp") phase
      IO.FS.rename (path ++ ".tmp") path
    catch _ => pure ()

def initialPhase (checked total : Nat) : String :=
  s!"initial-state obligation: {checked} of {total} concrete initial states checked"

/-- How far the initial-state obligation got. No timing: a result is the same
in every run (the check's `elapsed_ms` says how long an obligation that ended it ran).
`hash_misses`: projections found only by the full scan (`preflight`). -/
def initialJson (checked total abstractStates hashMisses : Nat) : Json :=
  Json.mkObj [("concrete_initial_states", toJson total), ("checked", toJson checked),
    ("abstract_initial_states", toJson abstractStates), ("hash_misses", toJson hashMisses)]

/-- Configuration, theory assumptions, the initial-state obligation and the
observation paths, in that order: `.error` ends the check with that result,
`.ok` reports the initial-state obligation and how the map observed each
path's steps (`pathClassesJson`). The obligation stops at `deadline`
(an `IO.monoMsNow`) with `budget_exhausted` and how many concrete initial
states it checked. `key` is a hash with `equal x y → key x = key y`: each
projection is looked for first among the abstract initial states of its key,
enumerated once. The verdict does not rest on that law: a projection missing
from its key's states is looked for among all of them before it is a violation,
and one found there is counted (`hash_misses`). -/
def preflight [Display ρ] [Display σ] [Display κ] [Display α]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool) (key : α → UInt64)
    (cfg : Config) (instanceId : Nat) (cancelToken : IO.CancelToken) (deadline : Option Nat := none)
    (phaseFile : String := "") : IO (Except Json (Json × Json)) := do
  let error := fun (msg : String) => .error (Json.mkObj [("error", toJson msg)])
  if let some msg := configError cfg c.names a.names then return error msg
  let badC := c.params.violatedAssumptions c.th
  let badA := a.params.violatedAssumptions a.th
  if !badC.isEmpty then return error s!"Concrete theory assumptions failed: {badC}"
  if !badA.isEmpty then return error s!"Abstract theory assumptions failed: {badA}"
  let start ← IO.monoMsNow
  -- Enumerating the initial states looks at no deadline: say so while it runs.
  -- A run stopped for a native checker no longer speaks for the check.
  updateStatus instanceId "initial-state obligation: enumerating the initial states"
  unless ← cancelToken.isSet do
    writePhase phaseFile "initial-state obligation: enumerating the initial states"
  let initial := c.system.initStates.filter (c.params.satisfiesConstraints c.th)
  let abstractInitial := a.system.initStates
  let index : Std.HashMap UInt64 (Array α) := abstractInitial.foldl (init := {}) fun m t =>
    m.alter (key t) fun ts => some ((ts.getD #[]).push t)
  let total := initial.length
  let mut checked := 0
  let mut misses := 0
  let mut reported := 0
  for s in initial do
    if ← cancelToken.isSet then return .error (Json.mkObj [("result", "cancelled")])
    let now ← IO.monoMsNow
    if now ≥ reported + 1000 then
      reported := now
      updateStatus instanceId (initialPhase checked total)
      writePhase phaseFile (initialPhase checked total)
    if deadline.any (now ≥ ·) then
      return .error (Json.mkObj [("result", "budget_exhausted"),
        ("termination_reason", Json.mkObj [("kind", "time_limit")]),
        ("phase", "initial_state_obligation"),
        ("initial_state_obligation", initialJson checked total abstractInitial.length misses),
        ("elapsed_ms", toJson (now - start))])
    let projected := project s
    if !(index.getD (key projected) #[]).any (equal projected ·) then
      if abstractInitial.any (equal projected ·) then
        misses := misses + 1
      else return .error (Json.mkObj [("result", "refinement_violation"), ("obligation", "initial"),
        ("concrete_state", Display.display s), ("projected_state", Display.display projected),
        ("abstract_initial_states", Display.display abstractInitial),
        ("trace", Trace.toJsonWithPicks ({ «theory» := c.th, initialState := s, steps := #[] } : Trace ρ σ κ) {}),
        ("elapsed_ms", toJson ((← IO.monoMsNow) - start))])
    checked := checked + 1
  let mut paths := #[]
  for path in cfg.observationPaths do
    match checkObservationPath c a project equal cfg path initial with
    | .ok classes => paths := paths.push (pathClassesJson path.name classes)
    | .error failure =>
      return .error (Json.mkObj ([("result", Json.str "observation_path_failed")] ++ failure.json path ++
        [("elapsed_ms", toJson ((← IO.monoMsNow) - start))]))
  return .ok (initialJson checked total abstractInitial.length misses, Json.arr paths)

/-- Render a violation of the wrapped system. Exception zero is a refinement
step violation; anything else is the concrete model's own. -/
def violationJson [Display ρ] [Display σ] [Display κ] [Display α] [Display κa]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (cfg : Config)
    (fingerprint : Json) (kind : ViolationKind) (t : Trace ρ σ κ) (picks : TracePicks) : Json :=
  match kind, t.failingStep with
  | .assertionFailure 0, some step =>
    let pre := t.lastState
    let p := policy cfg (c.kind step.transitionLabel)
    let before := project pre
    let after := project step.nextState
    let ts := a.system.tr a.th before
    let outcomes :=
      (ts.successes.filter (allows p <| a.kind ·.1) |>.map fun (l, s) =>
        Json.mkObj [("outcome", "success"), ("state", Display.display s), ("action", Display.display l)]) ++
      (ts.failures.filter (allows p <| a.kind ·.label) |>.map fun f =>
        Json.mkObj [("outcome", "assertion_failure"), ("exception_id", toJson f.error),
          ("state", Display.display f.state), ("action", Display.display f.label)])
    Json.mkObj [("result", "refinement_violation"), ("obligation", "step"),
      ("state_fingerprint", fingerprint), ("concrete_action", Display.display step.transitionLabel),
      ("concrete_pre_state", Display.display pre), ("concrete_post_state", Display.display step.nextState),
      ("projected_pre_state", Display.display before), ("projected_post_state", Display.display after),
      ("action_policy", toJson (reprStr p)),
      ("permitted_abstract_actions", toJson (a.names.filter (allows p))),
      ("abstract_outcomes", toJson outcomes),
      ("reason", "No permitted successful abstract successor equals the projection. Actions with no outcomes are disabled; stuttering requires any, stutter or actionOrStutter."),
      ("trace", t.toJsonWithPicks picks)]
  | .assertionFailure e, _ =>
    toJson (ModelCheckingResult.foundViolation fingerprint (.assertionFailure (decodeException e))
      (some t) picks : ModelCheckingResult ρ σ κ Json)
  | kind, _ =>
    toJson (ModelCheckingResult.foundViolation fingerprint kind (some t) picks :
      ModelCheckingResult ρ σ κ Json)

/-- The action of one of Veil's per-label statistics rows: the constructor of
its label (`{"$veil": "ctor", "name": "Act", …}`, as a module's labels display). -/
def actionOfStatLabel (label : Json) : Option String :=
  let label := if (label.getObjValD "relation_ambiguous").isNull then label else label.getObjValD "label"
  (ValueDisplay.ctor? label).map (·.2.1)

/-- Fold Veil's per-label statistics onto action names: the states each action
generated. -/
def countsOfStats (names : List Name) (stats : List ActionStatDisplay) : List (String × Nat) := Id.run do
  let mut totals : Std.HashMap String Nat := names.foldl (fun m n => m.insert n.toString 0) {}
  for row in stats do
    if let some act := actionOfStatLabel row.label then
      totals := totals.insert act (totals.getD act 0 + row.statesGenerated)
  return names.map fun n => (n.toString, totals.getD n.toString 0)

def coverageOfStats (names : List Name) (stats : List ActionStatDisplay) : Json :=
  Json.mkObj ((countsOfStats names stats).map fun (n, count) => (n, toJson count))

/-- What a breadth-first search's progress says of the first step at which an
action fires (`Config.probeLayers`): no path of at most `notWithin` steps fires
it, and, when `within` is known, some path of at most `within` steps does.

Each progress snapshot pairs the frontier depth `f` (the depth of the states
being expanded; initial states are at depth 0) with the actions' counts so far.
Every state shallower than `f` has been expanded, and no state deeper than `f`:
a count of 0 says the action fires at no step up to `f`, a positive one that it
fired at some step up to `f + 1`. -/
structure FiredBounds where
  notWithin : Nat := 0
  within : Option Nat := none

def FiredBounds.observe (b : FiredBounds) (frontier count : Nat) : FiredBounds :=
  if count == 0 then { b with notWithin := max b.notWithin frontier }
  else { b with within := some (min (b.within.getD (frontier + 1)) (frontier + 1)) }

instance : ToJson FiredBounds where
  toJson b := Json.mkObj [("not_within", toJson b.notWithin), ("within", toJson b.within)]

/-- Fold one progress snapshot into `fired` (`FiredBounds`). -/
def observeFired (names : List Name) (fired : IO.Ref (Std.HashMap String FiredBounds))
    (m : ModelCheckProgress) : IO Unit :=
  fired.modify fun bounds => (countsOfStats names m.actionStats).foldl
    (fun acc (name, count) => acc.insert name ((acc.getD name {}).observe m.diameter count)) bounds

/-- Veil's sequential `findReachable` (the same assumption check, restriction to
the state constraints, search and trace recovery), with the search polling its
cancel token every `pollMs`: Veil's polls every 60 s, so a search handed over to
its compiled form would run on beside it for up to a minute. -/
def findReachableSequential {ρ σ κ σₕ : Type} {T : Type → Type} [LabelTable κ T] [Display κ] {th : ρ}
    [fp : StateFingerprint σ σₕ] [Repr σₕ] [Inhabited σₕ]
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (pickSource : Unit → PickSource σ κ) (params : SearchParameters ρ σ)
    (pollMs instanceId : Nat) (cancelToken : IO.CancelToken) : IO (ModelCheckingResult ρ σ κ σₕ) := do
  let violations := params.violatedAssumptions th
  unless violations.isEmpty do
    setViolationFound instanceId
    return .foundViolation default (.assumptionFailure violations) none {}
  let sys := restrictSystemByStateConstraints sys params th
  let pickSource := fun _ => (pickSource ()).restrictByStateConstraints params th
  let ⟨sctx, h_fin⟩ ← breadthFirstSearchSequential (σₕ := σₕ) params sys pollMs instanceId cancelToken
  return searchResult sys pickSource params sctx.val.base (logLookup sctx.val.log) sctx.val.log.size
    (sctx.property.2.elim fun rep h => h.elim fun dep h =>
      ⟨rep, dep, h.log_invs, h.toViolationTerminationSound⟩) h_fin

/-- Keep a witness and its statistics in one atomic snapshot during replay. -/
structure BfsCandidate (ρ σ κ σₕ : Type) where
  result : ModelCheckingResult ρ σ κ σₕ
  progress : Option ModelCheckProgress
  canonical : Bool := false

/-- Veil's certified map/reduce BFS, with deterministic ordered shard merges. -/
def findReachableParallel {ρ σ κ σₕ : Type} {T : Type → Type} [LabelTable κ T] [Display κ] {th : ρ}
    [fp : StateFingerprint σ σₕ] [Repr σₕ] [Inhabited σₕ] [Ord σₕ]
    [Std.TransOrd σₕ] [Std.LawfulBEqOrd σₕ]
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (pickSource : Unit → PickSource σ κ) (params : SearchParameters ρ σ)
    (workers instanceId : Nat) (cancelToken : IO.CancelToken)
    (candidate : IO.Ref (Option (BfsCandidate ρ σ κ σₕ))) : IO (ModelCheckingResult ρ σ κ σₕ) := do
  let violations := params.violatedAssumptions th
  unless violations.isEmpty do
    setViolationFound instanceId
    return .foundViolation default (.assumptionFailure violations) none {}
  let sys := restrictSystemByStateConstraints sys params th
  let pickSource := fun _ => (pickSource ()).restrictByStateConstraints params th
  let ⟨mctx, h_fin⟩ ← breadthFirstSearchParallel (σₕ := σₕ)
    (Shard := TreeMapShard σₕ (LogEntry σₕ κ)) params sys { numSubTasks := workers }
    instanceId cancelToken
  let result := searchResult sys pickSource params mctx.val.base mctx.val.globalSeen.get? mctx.val.globalSeen.size
    (mctx.property.2.elim fun rep h => h.elim fun dep h =>
      ⟨rep, dep, h.log_invs, h.toViolationTerminationSound⟩) h_fin
  if let .foundViolation _ (.safetyFailure [n]) _ _ := result then
    if n == Budget.depthCutName then return result
  match result with
  | .foundViolation .. =>
    let progress := match (← getProgress instanceId).details with
      | .modelCheck p => some p | _ => none
    candidate.set (some { result, progress })
    -- Shard merges may discover another shortest witness. Replay the failing
    -- prefix in sequential order so the public counterexample is stable across
    -- worker counts. Successful searches keep the parallel path throughout.
    if ← shouldStop cancelToken instanceId then return result
    if let some refs ← getProgressRefs instanceId then
      refs.progressRef.modify fun p => { p with details := .modelCheck {} }
    let canonical ← findReachableSequential sys pickSource params 100 instanceId cancelToken
    if let .foundViolation _ (.safetyFailure [n]) _ _ := canonical then
      -- A synthetic depth cut is not a replacement for a real violation.
      if n == Budget.depthCutName then return result
    match canonical with
    | .foundViolation .. =>
      let progress := match (← getProgress instanceId).details with
        | .modelCheck p => some p | _ => none
      candidate.set (some { result := canonical, progress, canonical := true })
      return canonical
    | .cancelled => return result
    | _ =>
      -- Replay is only a presentation choice. Its failure to rediscover an
      -- already checked witness cannot turn that witness into a pass.
      return result
  | _ => return result

/-- Stop the search of `instanceId` at the `IO.monoMsNow` `deadline`, unless
`done` is set first; `hit` says it was stopped. Veil's search stops at its next
look at its cancel token (`pollMs`), for a handoff request as for a cancellation;
the caller's token stays its own. -/
def stopAt (deadline instanceId : Nat) (hit done : IO.Ref Bool) : IO Unit := do
  while !(← done.get) do
    if (← IO.monoMsNow) ≥ deadline then
      hit.set true
      requestHandoff instanceId
      return
    IO.sleep 50

/-- What a breadth-first search cut by its time limit covered, from its progress:
no verdict (`budget_exhausted`, as for a bounded symbolic check). Every state at a
depth below `frontier_depth` had all its steps checked; `completed_depth` is the
deepest such depth. -/
def timeCutJson (progress : Option ModelCheckProgress) (elapsedMs : Nat) : Json :=
  let m := progress.getD {}
  Json.mkObj <| [("result", Json.str "budget_exhausted"),
      ("termination_reason", Json.mkObj [("kind", "time_limit")]),
      ("explored_states", toJson m.distinctStates), ("states_found", toJson m.statesFound),
      ("frontier_depth", toJson m.diameter), ("frontier_size", toJson m.queue),
      ("elapsed_ms", toJson elapsedMs)] ++
    (if m.diameter == 0 then [] else [("completed_depth", toJson (m.diameter - 1))])

/-- Sample a search's progress until `done`: for each depth it is first seen
past, the time since `start` and the distinct states found by then, and for
each of the actions `names`, what each snapshot says of the first step at which
it fires (`FiredBounds`) (`Config.probeLayers`). -/
def sampleLayers (instanceId start : Nat) (names : List Name) (layers : IO.Ref (Array Json))
    (fired : IO.Ref (Std.HashMap String FiredBounds)) (done : IO.Ref Bool) : IO Unit := do
  let mut seen := 0
  while !(← done.get) do
    if let .modelCheck m := (← getProgress instanceId).details then
      if m.diameter > seen then
        let now ← IO.monoMsNow
        layers.modify (·.push (Json.mkObj [("depth", toJson (m.diameter - 1)),
          ("states", toJson m.distinctStates), ("elapsed_ms", toJson (now - start))]))
        seen := m.diameter
      observeFired names fired m
    IO.sleep 20

/-- Breadth-first search of the wrapped, budgeted concrete system, stopped at
`deadline` (an `IO.monoMsNow`) if it gets there. -/
@[noinline, nospecialize]
def bfs {ρ σ κ η α κa : Type} {T : Type → Type} [Hashable σ] [Display ρ] [Display σ] [Display κ]
    [Display α] [Display κa] [LabelTable κ T]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (cfg : Config) (instanceId : Nat) (cancelToken : IO.CancelToken) (pollMs : Nat := 1000)
    (deadline : Option Nat := none) (workers : Nat := 1)
    (diagnose : Option (Json → ViolationKind → Trace ρ σ κ → TracePicks → Json) := none) : IO Json := do
  -- The budget cuts every path at `maxDepth` steps, the failing step included.
  -- Whether the cut hid anything is decided by `depthProbe`, not by Veil's own
  -- depth bound, which lags behind the queue and misses the cut on narrow spaces.
  let depth := if cfg.maxDepth == 0 then none else some cfg.maxDepth
  let budget : Budget := { limits := cfg.actionLimits, depth }
  let wrapped := wrap c a project equal cfg
  let inner := innerParams c []
  let params := budget.params c.kind wrapped inner
  let params := if depth.isNone then params else
    { params with invariants := params.invariants ++ [budget.depthProbe c.kind wrapped inner] }
  let source := budget.pickSource c.kind (wrapPicks c a project equal cfg)
  let start ← IO.monoMsNow
  let (hit, done) := (← IO.mkRef false, ← IO.mkRef false)
  if let some d := deadline then
    let _ ← IO.asTask (prio := .dedicated) (stopAt d instanceId hit done)
  let layers ← IO.mkRef (#[] : Array Json)
  let fired ← IO.mkRef ({} : Std.HashMap String FiredBounds)
  if cfg.probeLayers then
    let _ ← IO.asTask (prio := .dedicated) (sampleLayers instanceId start c.names layers fired done)
  -- With a deadline, look up often enough to stop within half a second of it.
  let pollMs := if deadline.isSome then min pollMs 500 else pollMs
  let candidate ← IO.mkRef (none : Option (BfsCandidate ρ (BudgetState σ) κ Nat))
  let (result, saved) ← if workers > 1 then do
      let task ← IO.asTask (prio := .dedicated) <| findReachableParallel (σₕ := Nat)
        (budget.system c.kind wrapped) (fun _ => source) params workers instanceId cancelToken candidate
      -- The native process can return its last completed frontier without
      -- waiting for a large layer. nativeMain exits the process immediately
      -- after printing this result, terminating all outstanding worker tasks.
      let mut stopped := false
      while !(← IO.hasFinished task) do
        if ← shouldStop cancelToken instanceId then
          stopped := true
          break
        IO.sleep 20
      let saved ← candidate.get
      if stopped then pure (saved.map (·.result) |>.getD .cancelled, saved) else do
        let result ← IO.ofExcept (← IO.wait task)
        pure (result, ← candidate.get)
    else do
      let result ← findReachableSequential (σₕ := Nat) (budget.system c.kind wrapped) (fun _ => source) params
        pollMs instanceId cancelToken
      pure (result, none)
  done.set true
  let timedOut ← hit.get
  let elapsed := (← IO.monoMsNow) - start
  let progress : Option ModelCheckProgress := match (← getProgress instanceId).details with
    | .modelCheck m => some m
    | _ => none
  let progress := (saved.bind (·.progress)).or progress
  let json := match result with
    | .foundViolation _ (.safetyFailure [n]) _ _ =>
      if n == Budget.depthCutName then
        let explored := match progress with | some m => m.distinctStates | none => 0
        toJson (ModelCheckingResult.noViolationFound explored
          (.earlyTermination (.reachedDepthBound cfg.maxDepth)) : ModelCheckingResult ρ σ κ Nat)
      else Json.mkObj [("error", toJson s!"Unexpected invariant violation: {n}")]
    | .foundViolation fp kind (some t) picks =>
      (diagnose.getD (violationJson c a project cfg)) (toJson fp) kind (Trace.unbudget t) picks
    | .foundViolation fp kind none picks =>
      toJson (ModelCheckingResult.foundViolation fp kind none picks : ModelCheckingResult ρ σ κ Nat)
    | .noViolationFound n reason =>
      toJson (ModelCheckingResult.noViolationFound n reason : ModelCheckingResult ρ σ κ Nat)
    | .cancelled => if timedOut then timeCutJson progress elapsed else Json.mkObj [("result", "cancelled")]
  let stats := progress.map (·.actionStats) |>.getD []
  -- Every outcome says how long the search ran: closed, violated or cut (`timeCutJson`'s own value).
  let json := ((json.setObjVal! "workers" (toJson workers)).setObjVal! "elapsed_ms" (toJson elapsed)).setObjVal!
    "search_scope" (searchScope c cfg (if cfg.maxDepth == 0 then [] else [cfg.maxDepth]))
  let sampled ← layers.get
  let json := if cfg.probeLayers then json.setObjVal! "layers" (toJson sampled) else json
  -- The search's last snapshot too: a short search may end between two samples.
  if cfg.probeLayers then
    if let some m := progress then observeFired c.names fired m
  let bounds ← fired.get
  let json := if cfg.probeLayers then json.setObjVal! "first_fired"
      (Json.mkObj (c.names.map fun n => (n.toString, toJson (bounds.getD n.toString {})))) else json
  let hasCandidate := saved.isSome
  let isCanonical := saved.map (·.canonical) |>.getD false
  let json := if workers > 1 && hasCandidate then
      json.setObjVal! "counterexample_order" (toJson (if isCanonical then "sequential" else "parallel_before_time_limit"))
    else json
  return if stats.isEmpty then json else
    (json.setObjVal! "action_statistics" (toJson stats)).setObjVal! "action_coverage"
      (coverageOfStats c.names stats)

end Veil.ModelChecker.Refinement
