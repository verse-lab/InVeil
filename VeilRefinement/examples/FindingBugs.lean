import VeilRefinement

/-!
  # Example 2: what a refinement violation looks like

  Three typical mistakes, each caught by both search modes:

  1. a bug in the concrete model (a grant without holding the lock);
  2. a wrong action map (a step that changes the projection, mapped to stutter);
  3. a wrong `state_map` (the initial state does not project to an abstract one).

  ```
  lake env lean VeilRefinement/examples/FindingBugs.lean
  ```

  By default a violation is a Lean error, which is what you want in CI. This
  file turns that off so all checks run and print their counterexamples.
-/
open Lean Veil Veil.ModelChecker.Refinement

set_option veil.violationIsError false

veil module TokenAbstract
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
end TokenAbstract

-- The lock server of `LockServer.lean`, except that `HandleRequest` forgot
-- `require serverHoldsLock`: the server can hand out a second lock.
veil module BuggyLock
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
action HandleRequest (n : node) {
  require requestMsg n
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
#register_module
end BuggyLock

def tokenMap (handleRequest : ActionMatch := .action `Grant) : Config := {
  actionMap := [
    (`SendRequest, .stutter),
    (`HandleRequest, handleRequest),
    (`RecvGrant, .stutter),
    (`SendRelease, .stutter),
    (`HandleRelease, .action `Release)] }

/-! ## Bug 1: the concrete model is wrong

Expect `"result": "refinement_violation"`, `"obligation": "step"`,
`"concrete_action"` naming `HandleRequest`. The fields to read:

* `trace`: the concrete execution, ending in the failing step (`"failing": true`);
  BFS returns a *shortest* one: request from both clients, grant to the first,
  then grant to the second while the token is already out;
* `projected_pre_state` / `projected_post_state`: the abstract view of that step;
* `permitted_abstract_actions` and `abstract_outcomes`: what the abstract model
  could do from the projected pre-state (here: nothing, `Grant` needs the token
  at the server, so `abstract_outcomes` is empty). -/

refinement BuggyRef :
    BuggyLock.Two { node := Fin 2 } {}
    => TokenAbstract.Two { node := Fin 2 } {} {
  state_map c => {
    tokenAtServer := c.serverHoldsLock
    tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n
  }
}

#check_refinement BuggyRef (tokenMap)

-- Random walks find it as well; the report carries `seed` and `trace_index`,
-- and rerunning with that seed replays the same walk.
#check_refinement BuggyRef { tokenMap with mode := .simulate, timeLimit := 10, seed := 1 }

/-! ## Bug 2: the action map is wrong

`HandleRequest` moves the token away from the server, so mapping it to
`.stutter` is wrong even though the model is correct. Expect a step violation
on `HandleRequest` with `"permitted_abstract_actions": []`: under `.stutter`
only an unchanged projection is accepted.

(The same happens when a step is mapped to the wrong *named* action, e.g.
`.action `Release`: then `permitted_abstract_actions` is `["Release"]` and
`abstract_outcomes` shows what `Release` could have done instead.) -/

#check_refinement BuggyRef (tokenMap .stutter)

/-! ## Bug 3: the projection is wrong

If `state_map` says the token starts at a client, the projected initial state
is not an abstract initial state. This is checked before any search: expect
`"obligation": "initial"` and a one-state trace. -/

refinement WrongProjection : BuggyLock.Two => TokenAbstract.Two {
  state_map c => {
    tokenAtServer := !c.serverHoldsLock
    tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n
  }
}

#check_refinement WrongProjection (tokenMap)
