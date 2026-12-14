import VeilRefinement

/-!
  # Example 4: symbolic bounded model checking (BMC)

  The finite checks of the other examples fix a size (`node := Fin 3`). BMC asks
  an SMT solver instead: is there an execution of at most `depth` steps, **for
  any number of nodes**, whose last step breaks the simulation? Each depth is
  one query. The first satisfiable one is a shortest counterexample. If every
  depth up to `depth` is unsatisfiable, nothing breaks within that many steps.
  That is still a bounded result: nothing is claimed beyond `depth`.

  Run it with `lake lean`, **not** `lake env lean`. The SMT solver (cvc5) is a
  native library that only `lake lean` loads:

  ```
  lake build VeilRefinement
  lake lean VeilRefinement/examples/Symbolic.lean
  ```

  Every check below has an `expect`, so the file fails to elaborate as soon as a
  verdict differs from what the comments say. Each check also prints a readable
  message and one JSON line (`"kind":"refinement_bmc"`) on stdout.
-/
open Veil.ModelChecker.Refinement.Symbolic

/-! ## The models

The same lock service and token as in `LockServer.lean`.
BMC uses the exported modules with their sorts left abstract. -/

veil module TokenAbs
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
end TokenAbs

veil module LockConc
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
#register_module
end LockConc

/-! ## A symbolic refinement

Unlike `refinement`, a `symbolic_refinement` relates the *modules*, not finite
instances of them, so it has to say a little more:

* `sorts`: which concrete sort each abstract sort stands for;
* `theory_map th => { … }`: the abstract immutable fields, computed from the
  concrete theory `th`. It is optional when the abstract model has none (as
  here); see the last section;
* `state_map c => { … }`: as in `refinement`; write `state_map th c => …` to
  also read the concrete theory;
* `action_map`: one line per concrete action. Each line is one of:
  - `Act p q => Abs e₁ e₂`: abstract action `Abs` with these arguments
    (*witnesses*). The witnesses are terms over the concrete parameters, and
    `_` leaves one argument open.
  - `Act => Abs`: some step of `Abs`, with any arguments.
  - `Act => stutter`: the projection must not change.
  - `Act => any`: a stutter or any abstract step. Unlisted actions are `any`.

Witnesses are optional, but they make every query quantifier-free. Without
them the solver must show that *no* choice of abstract arguments works, which
is noticeably slower: at depth 6 here, about 4× the solver time (0.9 s against
3.8 s; with Lean's preprocessing, 6.5 s against 9.5 s in total). -/

symbolic_refinement LockRef : LockConc => TokenAbs {
  sorts node := node
  state_map c => { tokenAtServer := c.serverHoldsLock,
                   tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n }
  action_map
    HandleRequest n => Grant n
    HandleRelease n => Release n
    SendRequest => stutter
    RecvGrant => stutter
    SendRelease => stutter
}

/-! Options of `#check_refinement_bmc`:

* `depth` (required): the longest execution to check;
* `timeout`: seconds per solver call (default 60). A timeout is reported as
  `unknown`, never as success, and stops the run;
* `expect := holds | unknown | violation initial | violation assumptions |
  violation <d>`: make the command fail when the verdict is different;
* `show_queries := true`: log every generated query as a Lean `theorem`;
* `fmf := auto | on | off`: cvc5's finite model finding. `auto` (the default)
  first tries without it, which refutes fast, and retries with it on `unknown`,
  because only then does it find counterexamples. -/

-- Holds for every number of nodes, along every execution of up to 6 steps.
#check_refinement_bmc LockRef (depth := 6) (expect := holds)

/-! ## A wrong action map

`HandleRequest` takes the token from the server, so mapping it to `stutter` is
wrong. The shortest witness has two steps (`SendRequest`, then `HandleRequest`).
Expect `violation 2`; the message shows the concrete trace and the projected
pre- and post-states (`tokenAtServer` goes from `true` to `false`). -/

symbolic_refinement StutterMistake : LockConc => TokenAbs {
  sorts node := node
  state_map c => { tokenAtServer := c.serverHoldsLock,
                   tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n }
  action_map
    HandleRequest => stutter
    HandleRelease n => Release n
    SendRequest => stutter
    RecvGrant => stutter
    SendRelease => stutter
}

#check_refinement_bmc StutterMistake (depth := 4) (expect := violation 2)

/-! ## A wrong witness

`Grant n` is right; granting to "some default node" is not, unless there is
only one node. The solver picks two nodes and a request from the other one.
Expect `violation 2`. A finite check at `node := Fin 1` would have missed it,
because that instance has only one node. -/

symbolic_refinement WitnessMistake : LockConc => TokenAbs {
  sorts node := node
  state_map c => { tokenAtServer := c.serverHoldsLock,
                   tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n }
  action_map
    HandleRequest n => Grant default
    HandleRelease n => Release n
    SendRequest => stutter
    RecvGrant => stutter
    SendRelease => stutter
}

#check_refinement_bmc WitnessMistake (depth := 4) (expect := violation 2)

/-! ## Theories: `theory_map`

When the abstract model has immutable fields, `theory_map` defines them from
the concrete theory. If the abstract model also has `assumption`s, BMC first
checks that every concrete theory satisfying the concrete assumptions maps to
an abstract theory satisfying the abstract ones (`obligation: assumptions`).

Here the concrete model promotes along a strict order `lt`, and the abstract
one along a preorder `le` (reflexive and transitive). -/

veil module OrderConc
type node
immutable relation lt : node → node → Bool
individual leader : node
#gen_state
assumption [lt_irrefl] ¬ lt N N
assumption [lt_trans] lt X Y ∧ lt Y Z → lt X Z
after_init { leader := leader }
action Promote (n : node) {
  require lt leader n
  leader := n
}
#gen_spec
#register_module
end OrderConc

veil module OrderAbs
type node
immutable relation le : node → node → Bool
individual leader : node
#gen_state
assumption [le_refl] le N N = true
assumption [le_trans] le X Y ∧ le Y Z → le X Z
after_init { leader := leader }
action Advance (n : node) {
  require le leader n
  leader := n
}
#gen_spec
#register_module
end OrderAbs

-- `le a b := a = b ∨ lt a b` is a preorder: holds. (`th.lt a b || decide (a = b)`
-- works as well.)
symbolic_refinement OrderRef : OrderConc => OrderAbs {
  sorts node := node
  theory_map th => { le := fun a b => if a = b then true else th.lt a b }
  state_map c => { leader := c.leader }
  action_map
    Promote n => Advance n
}

#check_refinement_bmc OrderRef (depth := 4) (expect := holds)

-- `le := lt` is not reflexive, so `le_refl` fails for the mapped theory. This
-- is found before any execution is considered: expect `violation assumptions`.
symbolic_refinement StrictOrderRef : OrderConc => OrderAbs {
  sorts node := node
  theory_map th => { le := th.lt }
  state_map c => { leader := c.leader }
  action_map
    Promote n => Advance n
}

#check_refinement_bmc StrictOrderRef (depth := 4) (expect := violation assumptions)
