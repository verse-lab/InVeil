import VeilRefinement

/-!
  # Example 5: property transfer

  An abstraction is used to prove a concrete safety property `P_C` in three
  steps:

  1. **refinement** `C ⊑ A`: every concrete execution projects to an abstract
     one (`#check_refinement`, `#check_refinement_bmc`);
  2. **abstract proof** `A ⊨ □P_A`: the abstract model is safe (`#check_invariants`
     in `A`, usually with a strengthening invariant);
  3. **property transfer** `T`: the abstract property implies the concrete one
     through the projection,

     `∀ th s, C.assumptions th → P_A (theory_map th) (state_map th s) → P_C th s`.

  Steps 1 and 2 alone prove nothing about `P_C`. `#check_refinement_transfer`
  checks step 3 with an SMT solver, for every theory and every state (reachable
  or not), and for every size of the sorts. It is a single-state query: no
  transitions and no invariants, so its answer is exact, not bounded. It is
  worth running *before* proving `A`: it is the only one of the three checks
  that rejects a vacuous abstraction (a one-state `A` with a constant
  `state_map` refines every concrete model).

  `P_C` and `P_A` are the `safety` clauses of the two modules (not their
  `invariant`s). There is one query per concrete clause. When a clause fails,
  the check tells two cases apart with bounded model checking of `C` alone:

  * **case (a), `reachable_violation`**: some execution of `C` (of at most
    `classify_depth` steps, default 4) reaches a state violating the clause. The
    concrete model itself is unsafe, so no abstraction can help. Result:
    `does_not_transfer`.
  * **case (b), `not_reachable_within`**: no such execution was found, so the
    counterexample state is most likely unreachable. The abstraction is fine,
    but the concrete proof will need a concrete-only invariant `J` with
    `P_A (state_map s) ∧ J s → P_C s`. Result: `needs_concrete_invariant`.

  Run it with `lake lean` (the SMT solver is a native library):

  ```
  lake build VeilRefinement
  lake lean VeilRefinement/examples/Transfer.lean
  ```

  Every check has an `expect`, so the file fails to elaborate if a verdict
  differs from what the comments say. Each check also prints one JSON line
  (`"kind":"refinement_transfer"`) on stdout.
-/
open Veil.ModelChecker.Refinement.Symbolic

/-! ## The models

The lock service of the other examples, now with safety clauses. The concrete
model states three of them:

* `mutual_exclusion`: what the abstraction is for;
* `held_not_granted`: true on every reachable state (a client takes delivery of
  a grant before it holds the lock), but the projection merges `grantMsg n` and
  `holdsLock n` into one `tokenAt n`, so the abstraction cannot see it;
* `no_grant_and_request`: simply false: a client may request again while its
  grant is still in flight. -/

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
safety [mutual_exclusion] tokenAt N1 ∧ tokenAt N2 → N1 = N2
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
safety [mutual_exclusion] holdsLock N1 ∧ holdsLock N2 → N1 = N2
safety [held_not_granted] holdsLock N → ¬ grantMsg N
safety [no_grant_and_request] ¬ (grantMsg N ∧ requestMsg N)
#gen_spec
#register_module
end LockConc

/-! ## The property transfers

The optional `property` block of a `symbolic_refinement` says which abstract
clauses each concrete clause should follow from (comma-separated). Only the
listed concrete clauses are checked; the others are reported as `not_covered`,
which is not a failure (they may be proved some other way). Without a `property`
block, every concrete clause is checked against all abstract clauses together.

Here mutual exclusion transfers: two concrete owners would project to two
abstract owners. Expect `transfers`. -/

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
  property
    mutual_exclusion => mutual_exclusion
}

#check_refinement_bmc LockRef (depth := 4) (expect := holds)
#check_refinement_transfer LockRef (expect := transfers)

/-! ## Case (b): the concrete proof needs an invariant

`held_not_granted` does not follow from the abstract mutual exclusion: a state
where client 0 both holds the lock and has a grant in flight projects to a
single owner, so `mutual_exclusion` holds for its projection. That state is
unreachable, and the classification finds no violating execution within 4
steps. Expect `needs_concrete_invariant`: the abstraction is not rejected, and
the message says that the concrete proof will need an invariant `J` with
`mutual_exclusion (state_map s) ∧ J s → held_not_granted s`. -/

symbolic_refinement CaseB : LockConc => TokenAbs {
  sorts node := node
  state_map c => { tokenAtServer := c.serverHoldsLock,
                   tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n }
  property
    held_not_granted => mutual_exclusion
}

#check_refinement_transfer CaseB (expect := needs_concrete_invariant [held_not_granted])

/-! ## Case (a): the concrete model is wrong

`no_grant_and_request` fails too, but the classification finds an execution of
3 steps (SendRequest, HandleRequest, SendRequest) that violates it in `LockConc`
itself, and prints that trace. No abstraction can prove a property the concrete
model violates. Expect `does_not_transfer` (written `fails` in `expect`). -/

symbolic_refinement CaseA : LockConc => TokenAbs {
  sorts node := node
  state_map c => { tokenAtServer := c.serverHoldsLock,
                   tokenAt := fun n => c.grantMsg n || c.holdsLock n || c.releaseMsg n }
  property
    no_grant_and_request => mutual_exclusion
}

#check_refinement_transfer CaseA (expect := fails [no_grant_and_request])

/-! ## A vacuous abstraction

A one-state abstract model with a constant `state_map` refines every concrete
model: the projection never changes, so every concrete step is a stutter. BMC
cannot reject it. Property transfer does: `mutual_exclusion` does not follow
from `always_alive`. The check also asks whether the abstract clauses rule out
the projection of *any* concrete state. Here they do not, so the result marks
the clause as `vacuous`, and the message says the abstraction carries no
information about it. -/

veil module Trivial
type node
individual alive : Bool
#gen_state
after_init { alive := true }
safety [always_alive] alive
#gen_spec
#register_module
end Trivial

symbolic_refinement Vacuous : LockConc => Trivial {
  sorts node := node
  state_map c => { alive := true }
  property
    mutual_exclusion => always_alive
}

#check_refinement_bmc Vacuous (depth := 4) (expect := holds)
#check_refinement_transfer Vacuous (expect := needs_concrete_invariant [mutual_exclusion])

/-! Options of `#check_refinement_transfer`:

* `classify_depth` (default 4): the depth of the reachability check that
  classifies a failing clause. `0` skips it, and a failure is then reported as
  `unknown` (it is not known which case it is);
* `timeout`, `fmf`, `show_queries`: as for `#check_refinement_bmc`;
* `expect := transfers | needs_concrete_invariant [c, …] | fails [c, …]`:
  make the command fail when the verdict is different. The clause list must be
  exactly the failing clauses (all failing clauses for
  `needs_concrete_invariant`, the reachable ones for `fails`).

If the abstract model has `assumption`s, the check first discharges
`C.assumptions th → A.assumptions (theory_map th)` and only then assumes the
abstract assumptions. If that fails, it is reported and they are not assumed. -/
