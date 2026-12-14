import VeilRefinement

/-!
  # Example 3: large state spaces, budgets and random walks

  A two-phase counter whose state space is infinite (`count : Nat`), with a bug
  that only shows on the *third* increment. It shows the knobs for searching a
  space you cannot enumerate, and how to read a "no violation" that came from a
  bounded search.

  ```
  lake env lean VeilRefinement/examples/Budgets.lean
  ```
-/
open Lean Veil Veil.ModelChecker.Refinement

set_option veil.violationIsError false

veil module CounterAbstract
individual count : Nat
#gen_state
after_init { count := 0 }
action Inc { count := count + 1 }
#gen_spec
-- No uninterpreted sorts and no theory: both arguments are empty.
#register_module
end CounterAbstract

-- A client requests an increment, the server applies it. The server has a bug:
-- going from 2 to 3 it adds 2.
veil module CounterConcrete
individual pending : Bool
individual count : Nat
#gen_state
after_init { pending := false; count := 0 }
action Request { require ¬ pending; pending := true }
action Apply {
  require pending
  pending := false
  if count = 2 then count := count + 2 else count := count + 1
}
#gen_spec
#register_module
end CounterConcrete

refinement CounterRef : CounterConcrete.Inst {} {} => CounterAbstract.Inst {} {} {
  state_map c => { count := c.count }
}

def counterMap : Config := { actionMap := [(`Request, .stutter), (`Apply, .action `Inc)] }

/-! ## Action budgets: `actionLimits`

Without bounds this BFS would never end. `actionLimits := [(A, k)]` lets every
path take action `A` at most `k` times (unlisted actions are unlimited; `0`
disables an action). The bug needs three `Apply`s.

With a budget of 2, expect `no_violation_found`. **Read it carefully:** the
termination reason is still `explored_all_reachable_states`, meaning every state
reachable *within the budget*; the budget itself is listed under
`search_scope.actionLimits`. A budgeted "no violation" is bounded evidence, not a
complete check of the instance. -/

#check_refinement CounterRef { counterMap with actionLimits := [(`Apply, 2)] }

-- With a budget of 3 the bug is in scope: expect a step violation on `Apply`
-- with projected count 2 → 4, after Request, Apply, Request, Apply, Request.
#check_refinement CounterRef { counterMap with actionLimits := [(`Apply, 3)] }

/-! ## Depth bound: `maxDepth`

`maxDepth := d` cuts every path after `d` steps. The failing step is the sixth,
so `maxDepth := 5` reports `no_violation_found` with
`"termination_reason": {"kind": "early_termination", ... "reached_depth_bound" ...}`
(the search was cut, unlike the budget case above), and `maxDepth := 6` finds it. -/

#check_refinement CounterRef { counterMap with maxDepth := 5 }
#check_refinement CounterRef { counterMap with maxDepth := 6 }

/-! ## Random walks: `mode := .simulate`

The usual way to search a space this size: no budget needed, each walk is cut at
`maxSteps`. Options:

* `timeLimit` (seconds, default 60): total wall-clock budget; `0` = none;
* `numTraces` (default 0 = unlimited): stop after this many walks;
* `maxSteps` (default 100): length of each walk (also capped by `maxDepth`);
* `seed` (default 0 = fresh): walk `i` draws from element `i` of a SplitMix64
  stream started at `seed`, so the walks of a run, and runs with nearby seeds,
  are independent; the same seed replays the same walks.

`actionLimits`, `maxDepth`, `actionMap` and state constraints apply exactly as
in BFS. Expect a violation with `seed` and `trace_index`; the two runs below use
the same seed and so report the same walk and the same trace. -/

#check_refinement CounterRef { counterMap with mode := .simulate, timeLimit := 5, maxSteps := 10, seed := 7 }
#check_refinement CounterRef { counterMap with mode := .simulate, timeLimit := 5, maxSteps := 10, seed := 7 }

/-! Walks that are too short never reach the bug: with `maxSteps := 5` expect
`no_violation_found` with `"termination_reason": {"kind": "trace_limit"}` after
`numTraces` walks, a `depth_histogram` showing every walk stopped at 5 steps,
and `action_coverage` showing how often each action ran. -/

#check_refinement CounterRef { counterMap with mode := .simulate, numTraces := 200, maxSteps := 5, seed := 7 }

/-! ## Observation paths: guarding against a vacuous projection

A refinement can hold for a bad reason: if `state_map` threw away the field
that matters, many steps would be trivially invisible. An observation path
replays one exact concrete execution an author names and reports how the map
observed each of its steps (`observation_path_steps`): the abstract action it
took, `stutter`, or `<Action>.unchanged` for an abstract action that left the
abstract state as it was. Each step names its action, the values of its
parameters (`args := json% {"n": 1}`) and, where those leave several
transitions, fields of the state it leads to (`post`); `initial` gives fields
of the initial state. Nothing is searched: a step that names no transition, or
more than one, is reported as `observation_path_failed`, as is a step the map
does not permit. Paths are checked before the search.

(The step's action is `act` because `action` is a Veil keyword.) -/

def firstIncrement : ObservationPath :=
  { name := "first_increment", steps := [{ act := `Request }, { act := `Apply }] }

-- Passes the path, then searches as usual: expect `observation_path_steps` to
-- give `Apply` the class `Inc`, then the same violation as above.
#check_refinement CounterRef { counterMap with observationPaths := [firstIncrement], actionLimits := [(`Apply, 3)] }

-- A projection that forgets the counter. With `Apply` mapped to `.any` it would
-- pass every search, since every step looks like a stutter. `counterMap` maps
-- it to `Inc`, which the forgotten counter cannot match, so the check stops at
-- the path, before searching: expect `"result": "observation_path_failed"`,
-- `"step": 1`, `"reason": "no permitted abstract step matches the projection"`.
set_option linter.unusedVariables false in
refinement ForgetfulRef : CounterConcrete.Inst => CounterAbstract.Inst {
  state_map c => { count := 0 }
}

#check_refinement ForgetfulRef { counterMap with observationPaths := [firstIncrement], actionLimits := [(`Apply, 3)] }
