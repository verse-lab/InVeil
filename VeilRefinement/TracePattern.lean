import VeilRefinement.Replay

/-! The matcher and search for a subsequence of parameterized model actions. -/
namespace Veil.ModelChecker.Refinement.TracePattern
open Lean Veil.ModelChecker Veil.ModelChecker.Concrete

structure Stage (ρ σ κ : Type) where
  actionName : String
  accepts : Array κ → κ → Bool
  forbidden : Array κ → κ → Bool := fun _ _ => false
  before : ρ → σ → Bool := fun _ _ => true
  after : ρ → σ → Bool := fun _ _ => true
  within : Option Nat := none
  /-- Variable names and label parameters, for reporting only. -/
  captures : Array (String × String) := #[]

structure Options (ρ σ κ : Type) where
  stages : Array (Stage ρ σ κ)
  goal : Option (SafetyProperty ρ σ) := none
  goalWithin : Nat := 0
  bfsDepth : Nat := 4
  bfsNodes : Nat := 128
  bfsStall : Nat := 8

private structure Cursor (κ : Type) where
  labels : Array κ := #[]
  positions : Array Nat := #[]
  deriving Inhabited

private def advance (options : Options ρ σ κ) (th : ρ) (pre : σ) (label : κ) (post : σ)
    (step : Nat) (cursors : Array (Cursor κ)) : Array (Cursor κ) := Id.run do
  let mut next := #[]
  -- Any step can start the subsequence, even with other matches already underway.
  for cursor in cursors.push {} do
    let age := step - cursor.positions.back?.getD step
    match options.stages[cursor.labels.size]? with
    | none =>
      if age ≤ options.goalWithin then next := next.push cursor
    | some stage =>
      if stage.within.all (age ≤ ·) &&
          stage.accepts cursor.labels label && stage.before th pre && stage.after th post then
        next := next.push { labels := cursor.labels.push label, positions := cursor.positions.push step }
      -- A forbidden step invalidates the waiting branch only: the gap excludes both endpoints.
      if !cursor.labels.isEmpty && stage.within.all (age < ·) && !stage.forbidden cursor.labels label then
        next := next.push cursor
  return next

private def cursorKey (options : Options ρ σ κ) (depth : Nat) (c : Cursor κ) : Array κ × Nat :=
  let limit := match options.stages[c.labels.size]? with
    | some stage => stage.within
    | none => some options.goalWithin
  (c.labels, if limit.isSome then depth - c.positions.back?.getD depth else 0)

private def compact [BEq κ] (options : Options ρ σ κ) (depth : Nat)
    (cursors : Array (Cursor κ)) : Array (Cursor κ) := Id.run do
  let mut keys := #[]
  let mut output := #[]
  for c in cursors do
    let key := cursorKey options depth c
    unless keys.contains key do
      keys := keys.push key
      output := output.push c
  return output

private structure Node (ρ σ κ : Type) where
  path : Trace ρ σ κ
  cursors : Array (Cursor κ) := #[]
  matchedHere : Array (Cursor κ) := #[]

private def Node.progress (n : Node ρ σ κ) : Nat :=
  n.cursors.foldl (fun best c => max best c.labels.size) 0

private def targetHolds (options : Options ρ σ κ) (n : Node ρ σ κ) : Bool :=
  n.progress == options.stages.size &&
    options.goal.all (fun goal => !goal.holdsOn n.path.theory n.path.lastState)

private def successors [BEq κ] (options : Options ρ σ κ) (c : Model ρ σ κ)
    (n : Node ρ σ κ) (seed : Option Nat) : IO (List (Node ρ σ κ)) := do
  let pre := n.path.lastState
  let depth := n.path.steps.size
  let ts ← match seed with
    | none => pure (c.system.tr c.th pre)
    | some seed => Window.salted (Window.stepSalt seed depth) fun _ => c.system.tr c.th pre
  return ts.successes.filterMap fun (label, post) =>
    if c.params.satisfiesConstraints c.th post then
      let cursors := advance options c.th pre label post (depth + 1) n.cursors
      some { path := n.path.push { transitionLabel := label, nextState := post },
             cursors := compact options (depth + 1) cursors,
             matchedHere := cursors.filter (·.positions.back? == some (depth + 1)) }
    else none

private def stopped (exec : Execution) (cancel : IO.CancelToken) : IO Bool := do
  if ← cancel.isSet then return true
  return exec.deadline.any ((← IO.monoMsNow) ≥ ·)

private def seenEquivalent [BEq κ] (options : Options ρ σ κ) (equal : σ → σ → Bool)
    (n : Node ρ σ κ) (other : Node ρ σ κ) : Bool :=
  equal n.path.lastState other.path.lastState &&
    (n.cursors.map (cursorKey options n.path.steps.size)) ==
      (other.cursors.map (cursorKey options other.path.steps.size))

/-- Complete breadth-first layers up to the local bounds. For identical search
nodes the shallower occurrence has at least as many remaining search steps. -/
private def lookAhead [Hashable σ] [BEq κ] (options : Options ρ σ κ) (c : Model ρ σ κ)
    (equal : σ → σ → Bool) (start : Node ρ σ κ) (depth : Nat)
    (exec : Execution) (cancel : IO.CancelToken) : IO (Option (Node ρ σ κ)) := do
  let mut seen : Std.HashMap UInt64 (Array (Node ρ σ κ)) :=
    ({} : Std.HashMap UInt64 _).insert (hash start.path.lastState) #[start]
  let mut queue := #[start]
  let mut head := 0
  while h : head < queue.size do
    if ← stopped exec cancel then return none
    let n := queue[head]
    head := head + 1
    if n.path.steps.size - start.path.steps.size ≥ depth then break
    for child in ← successors options c n none do
      if targetHolds options child || child.progress > start.progress then return some child
      let key := hash child.path.lastState
      let bucket := seen.getD key #[]
      if queue.size < options.bfsNodes && !bucket.any (seenEquivalent options equal child) then
        seen := seen.insert key (bucket.push child)
        queue := queue.push child
  return none

private def natField (j : Json) (name : String) : Nat :=
  (j.getObjValAs? Nat name).toOption.getD 0

private def preferred (a b : Json) : Bool :=
  let ma := natField a "matched"
  let mb := natField b "matched"
  let sa := natField a "depth"
  let sb := natField b "depth"
  ma > mb || (ma == mb && (sa < sb || (sa == sb && natField a "trace_index" < natField b "trace_index")))

/-- Keep at most five different execution prefixes, using a stable ranking. -/
private def topPrefixes (rows : Array Json) : Array Json := Id.run do
  let mut best := #[]
  for row in rows.toList.mergeSort (fun a b => !preferred b a) do
    if best.size == 5 then break
    unless best.any (fun prev => prev.getObjValD "trace" == row.getObjValD "trace") do
      best := best.push row
  return best

private def prefixJson [Display ρ] [Display σ] [Display κ] (options : Options ρ σ κ)
    (path : Trace ρ σ κ) (cursor : Cursor κ) (index : Nat) (truncate : Bool := true) : Json := Id.run do
  let depth := if truncate then cursor.positions.back?.getD 0 else path.steps.size
  let mut bindings := []
  for (stage, label) in options.stages.toList.zip cursor.labels.toList do
    let args := ((ValueDisplay.ctor? (Display.display label)).map (·.2.2)).getD #[]
    for (varName, paramName) in stage.captures do
      if let some (_, value) := args.find? (·.1 == some paramName) then
        unless bindings.any (·.1 == varName) do bindings := bindings ++ [(varName, value)]
  let recorded := Trace.toJsonWithPicks ({ path with steps := path.steps.extract 0 depth }) {}
  return Json.mkObj [("trace", recorded), ("trace_index", toJson index), ("depth", toJson depth),
    ("matched", toJson cursor.labels.size), ("matched_steps", toJson cursor.positions),
    ("bindings", Json.mkObj bindings),
    ("next_action", toJson (options.stages[cursor.labels.size]?.map (·.actionName)))]

private def record [Display ρ] [Display σ] [Display κ] (options : Options ρ σ κ)
    (n : Node ρ σ κ) (index : Nat) (best : Array Json) : Array Json :=
  let bestMatch := n.matchedHere.foldl (fun best c =>
    if best.all (fun p : Cursor κ => p.labels.size < c.labels.size) then some c else best) none
  match bestMatch with
  | none => best
  | some cursor => topPrefixes (best.push (prefixJson options n.path cursor index))

/-- Match the witness again on the re-executed steps. Check the specific
positions so the reported value bindings refer to this very execution. -/
private def confirm [Display ρ] [Display σ] [Display κ] [BEq κ]
    (options : Options ρ σ κ) (c : Model ρ σ κ) (witness : Json) (target : Bool) :
    Option Json := Id.run do
  let .ok r := Replay.replay c (witness.getObjValD "trace") | return none
  let positions := (witness.getObjValAs? (Array Nat) "matched_steps").toOption.getD #[]
  let mut cursors := #[]
  for ((pre, label, post), i) in r.steps.toList.zipIdx do
    let step := i + 1
    cursors := (advance options c.th pre label post step cursors).filter fun m =>
      m.positions == positions.extract 0 m.positions.size
  unless cursors.any (·.positions == positions) &&
      (!target || options.goal.all (fun g => !g.holdsOn c.th (r.steps.back?.map (·.2.2) |>.getD r.first))) do
    return none
  for (st, index) in r.states.toList.zipIdx do
    let failed := c.properties.filterMap fun property =>
      if property.holdsOn c.th st then none else some property.name
    unless failed.isEmpty do
      let bad := Json.mkObj [("state", toJson index), ("clauses", toJson failed)]
      return some (witness.setObjVal! "safety_violation" bad)
  return some (witness.setObjVal! "safety_violation" .null)

private def format (status reason : String) (seed traces : Nat) (best : Array Json) : Json :=
  Json.mkObj [("kind", "guided_walk"), ("result", toJson status), ("seed", toJson seed),
    ("traces_run", toJson traces), ("termination_reason", Json.mkObj [("kind", toJson reason)]),
    ("best_prefixes", toJson best)]

def isResult (j : Json) : Bool := j.getObjValD "kind" == .str "guided_walk"

def isHit (j : Json) : Bool :=
  isResult j && (j.getObjValD "result" == .str "pattern_found" || j.getObjValD "result" == .str "target_violation")

private def prefixes (row : Json) : Array Json :=
  (row.getObjValAs? (Array Json) "best_prefixes").toOption.getD #[]

/-- The interpreter and checker restart the same stream, but a deadline can
let them see different prefixes. Keep their combined evidence without summing
their overlapping walk counts. -/
def mergeHandoff (native : Json) (interp : Option Json) : Json := Id.run do
  let some before := interp | return native
  if !isResult native || !isResult before || isHit native || !(native.getObjValD "error").isNull then
    return native
  let best := topPrefixes (prefixes native ++ prefixes before)
  let status := if best.any (fun p => natField p "matched" == natField native "pattern_length") then
      Json.str "pattern_matched"
    else native.getObjValD "result"
  return (native.setObjVal! "result" status).setObjVal! "best_prefixes" (toJson best)

def merge (rows : Array Json) (workers : Nat) : Json := Id.run do
  let mut selected := Json.null
  let mut hit := Json.null
  let mut matched := false
  let mut traces := 0
  let mut best := #[]
  for row in rows do
    if isHit row && (hit.isNull || natField row "trace_index" < natField hit "trace_index") then
      hit := row
    if selected.isNull || !(row.getObjValD "error").isNull ||
        ((selected.getObjValD "error").isNull &&
          row.getObjValD "termination_reason" != Json.mkObj [("kind", "trace_limit")]) then
      selected := row
    traces := traces + natField row "traces_run"
    matched := matched || row.getObjValD "result" == .str "pattern_matched"
    best := topPrefixes (best ++ prefixes row)
  let result := if !hit.isNull then hit else
    let selected := if matched && (selected.getObjValD "error").isNull then
      selected.setObjVal! "result" "pattern_matched"
    else selected
    selected.setObjVal! "best_prefixes" (toJson best)
  return (result.setObjVal! "workers" (toJson workers)).setObjVal! "traces_run"
    (toJson (if hit.isNull then traces else min traces (natField hit "trace_index" + 1)))

def run [Hashable σ] [Display ρ] [Display σ] [Display κ] [BEq κ]
    (options : Options ρ σ κ) (c : Model ρ σ κ) (equal : Option (σ → σ → Bool))
    (cfg : Config) (exec : Execution) : IO Json := do
  if let some bounds := c.window then Window.useBounds bounds
  Window.resetUsage
  let seed ← if cfg.seed != 0 then pure cfg.seed else match exec.seed with
    | none => freshSeed
    | some s => pure s
  let output := fun status reason traces best =>
    let result := (format status reason seed traces best)
      |>.setObjVal! "bfs_available" (toJson (equal.isSome && c.window.isNone))
      |>.setObjVal! "pattern_length" (toJson options.stages.size)
      |>.setObjVal! "max_steps" (toJson cfg.maxSteps)
    if let some bounds := c.window then result.setObjVal! "window" (bounds.toJson true) else result
  if options.stages.isEmpty || (cfg.numTraces == 0 && exec.deadline.isNone && cfg.timeLimit == 0) then
    return Json.mkObj [("kind", "guided_walk"), ("result", "error"),
      ("error", "guided walk needs a pattern and a trace or time limit")]
  if !exec.skipPreflight then
    let unmet := c.params.violatedAssumptions c.th ++
      (← windowedAssumptionsFailing c)
    unless unmet.isEmpty do
      return (output "invalid_instance" "assumptions" 0 #[]).setObjVal! "assumptions" (toJson unmet)
    if let some bounds := c.window then
      let over := windowHavocsTooLarge c bounds.havocCap
      unless over.isEmpty do
        return (windowHavocError over bounds.havocCap).setObjVal! "kind" "guided_walk"
    if exec.preflightOnly then return Json.mkObj [("result", "preflight_ok")]
  let start ← IO.monoMsNow
  let ownDeadline := if cfg.timeLimit == 0 then none else some (start + cfg.timeLimit * 1000)
  let deadline := match ownDeadline, exec.deadline with
    | some a, some b => some (min a b)
    | a, b => a <|> b
  let exec := { exec with deadline }
  let cancel ← match exec.progress with | some (_, token) => pure token | none => IO.CancelToken.new
  let inits := c.system.initStates.filter (c.params.satisfiesConstraints c.th) |>.toArray
  if inits.isEmpty then return output "pattern_not_found" "no_initial_states" 0 #[]
  let mut traces := 0
  let mut best := #[]
  let mut reason := "trace_limit"
  let mut bestMatched := false
  repeat
    let index := exec.workerIndex + traces * max 1 exec.workers
    if cfg.numTraces != 0 && index ≥ cfg.numTraces then break
    unless exec.walkLimitFile.isEmpty do
      let limit ← try pure (← IO.FS.readFile exec.walkLimitFile).trimAscii.toNat? catch _ => pure none
      if limit.any (index > ·) then break
    if ← stopped exec cancel then
      reason := if ← cancel.isSet then "cancelled" else "time_limit"
      break
    if c.window.isSome then Window.resetBases
    let walkSeed := walkSeed seed index
    let (initial, rand) := randNat (mkStdGen walkSeed) 0 (inits.size - 1)
    let mut rand := rand
    let some startState := inits[initial]? | break
    let mut node : Node ρ σ κ := { path := { «theory» := c.th, initialState := startState, steps := #[] } }
    let mut farthest := 0
    let mut idle := 0
    let mut bridges := 0
    while node.path.steps.size < cfg.maxSteps do
      if ← stopped exec cancel then break
      let depth := min options.bfsDepth (cfg.maxSteps - node.path.steps.size)
      let bridge ← if idle ≥ options.bfsStall && node.progress > 0 && depth > 0 && c.window.isNone then
          match equal with
          | some eq => lookAhead options c eq node depth exec cancel
          | none => pure none
        else pure none
      if let some continued := bridge then
        node := continued
        bridges := bridges + 1
        idle := 0
      else
        if idle ≥ options.bfsStall then idle := 0
        let successors ← successors options c node (some walkSeed)
        if successors.isEmpty then break
        let advanced := successors.filter (!·.matchedHere.isEmpty)
        let (chance, rand') := randNat rand 0 3
        let choices := (if chance != 0 && !advanced.isEmpty then advanced else successors).toArray
        let (selected, rand') := randNat rand' 0 (choices.size - 1)
        rand := rand'
        node := choices[selected]?.getD node
      if node.progress > farthest then
        farthest := node.progress
        idle := 0
      else idle := idle + 1
      best := record options node index best
      bestMatched := bestMatched || node.progress == options.stages.size
      if targetHolds options node then
        if let some cursor := node.cursors.find? (·.labels.size == options.stages.size) then
          let witness := (prefixJson options node.path cursor index false).setObjVal! "local_bfs_bridges" (toJson bridges)
          if let some witness := confirm options c witness true then
            let status := if options.goal.isSome then "target_violation" else "pattern_found"
            return ((output status "matched" (traces + 1) #[]).setObjVal! "witness" witness)
              |>.setObjVal! "trace_index" (toJson index)
    if ← stopped exec cancel then
      reason := if ← cancel.isSet then "cancelled" else "time_limit"
      break
    traces := traces + 1
  let mut confirmed := #[]
  for w in best do
    if c.window.isSome then Window.resetBases
    if let some checked := confirm options c w false then confirmed := confirmed.push checked
  let matched := bestMatched && confirmed.any (fun w => natField w "matched" == options.stages.size)
  let status := if reason == "cancelled" then "cancelled" else
    if matched then "pattern_matched" else "pattern_not_found"
  return output status reason traces confirmed

end Veil.ModelChecker.Refinement.TracePattern
