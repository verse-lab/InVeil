import VeilRefinement

/-!
  # Example 1: a lock server refines a token

  The smallest complete refinement check. Run it from the repository root:

  ```
  lake build VeilRefinement
  lake env lean VeilRefinement/examples/LockServer.lean
  ```

  Each `#check_refinement` prints one JSON object (see `README.md`).

  The *abstract* model is a single token that is either at the server or at one
  client. The *concrete* model is a lock service over an asynchronous channel:
  a hand-off from the server to a client takes three steps (the grant is sent,
  then received), and the way back takes two (a release is sent, then handled).
  The refinement says: if you squint at the concrete model through `state_map`,
  every concrete step is either invisible or one abstract step.
-/
open Lean Veil Veil.ModelChecker.Refinement

/-! ## The abstract model -/

veil module LockAbstract

type node
individual tokenAtServer : Bool
relation tokenAt : node → Bool

#gen_state

after_init {
  tokenAtServer := true
  tokenAt N := false
}

action Grant (n : node) {
  require tokenAtServer
  tokenAtServer := false
  tokenAt n := true
}

action Release (n : node) {
  require tokenAt n
  tokenAt n := false
  tokenAtServer := true
}

#gen_spec

#register_module

end LockAbstract

/-! ## The concrete model -/

veil module LockConcrete

type node
individual serverHoldsLock : Bool
relation requestMsg : node → Bool
relation grantMsg : node → Bool
relation releaseMsg : node → Bool
relation holdsLock : node → Bool

#gen_state

after_init {
  serverHoldsLock := true
  requestMsg N := false
  grantMsg N := false
  releaseMsg N := false
  holdsLock N := false
}

action SendRequest (n : node) { requestMsg n := true }

action DropRequest (n : node) {
  require requestMsg n
  requestMsg n := false
}

action HandleRequest (n : node) {
  require requestMsg n
  require serverHoldsLock
  requestMsg n := false
  serverHoldsLock := false
  grantMsg n := true
}

action RecvGrant (n : node) {
  require grantMsg n
  grantMsg n := false
  holdsLock n := true
}

action SendRelease (n : node) {
  require holdsLock n
  holdsLock n := false
  releaseMsg n := true
}

action HandleRelease (n : node) {
  require releaseMsg n
  releaseMsg n := false
  serverHoldsLock := true
}

#gen_spec

-- The concrete instance must use the same finite sorts as the abstract one.
#register_module

end LockConcrete

/-! ## The refinement

`state_map c => { ... }` builds an abstract state from a concrete one. `c` has
the concrete state fields (relations are Boolean functions); the record must
give every abstract field, and Lean type-checks it. Here the token is "at" a
client from the moment the grant is sent until the release is handled. -/

refinement LockRef :
    LockConcrete.Three { node := Fin 3 } {}
    => LockAbstract.Three { node := Fin 3 } {} {
  state_map c => {
    tokenAtServer := c.serverHoldsLock
    tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n
  }
}

/-! ## Which abstract step each concrete action is

Every concrete action is mapped to one of:
* `.stutter`: the projection must not change;
* `.action A`: some step of abstract action `A` must go from the projected
  pre-state to the projected post-state (even if the projection is unchanged);
* `.actionOrStutter A`: either of the above, with `A` only (for an action that
  is sometimes `A` and sometimes nothing, e.g. a duplicate receipt);
* `.any` (the default for unlisted actions): either of the above, with any
  abstract action.

Being explicit is stronger than the default: with `.any` everywhere, a concrete
step that happens to match the *wrong* abstract action is still accepted. -/

def lockConfig : Config := {
  actionMap := [
    (`SendRequest, .stutter),
    (`DropRequest, .stutter),
    (`HandleRequest, .action `Grant),
    (`RecvGrant, .stutter),
    (`SendRelease, .stutter),
    (`HandleRelease, .action `Release)] }

/-! ## Check 1: exhaustive BFS

Explores every reachable concrete state of the instance (80 here) and checks
the obligation on every transition. Expect `"result": "no_violation_found"`
with `"termination_reason": {"kind": "explored_all_reachable_states"}`. That is
a complete answer, but only for `node := Fin 3`. -/

#check_refinement LockRef lockConfig

/-! ## Check 2: random walks with a time budget

`mode := .simulate` runs random walks of at most `maxSteps` steps until a
violation is found or `timeLimit` seconds have passed. At every visited state it
checks *all* outgoing transitions, not only the one it takes. Expect
`"result": "no_violation_found"` with `"termination_reason": {"kind": "time_limit"}`,
plus `traces_run`, `depth_histogram`, and `action_coverage` (how often each
concrete action was taken: a zero there means that action was never tested).

This never proves anything; it is for models whose state space is too large to
explore. `seed := 42` makes the run reproducible; leave it at `0` for a fresh
seed (the seed actually used is always reported). -/

#check_refinement LockRef { lockConfig with mode := .simulate, timeLimit := 3, maxSteps := 30, seed := 42 }
