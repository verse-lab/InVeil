import VeilChain
import ShrinkVCPremises
import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement

/-! PaxosCommit.tla, with the initial-state TypeOK_Init theorem. -/
veil module TransactionCommitPaxosCommit

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type rm
type acceptor
type majority
type ballot
type promiseSet

enum resourceState = {Working, RMPrepared, Committed, RMAborted}
enum vote = {NoVote, Prepared, Aborted}

immutable function number : ballot → Int
immutable individual zeroBallot : ballot
immutable relation inRM : rm → Bool
immutable relation inAcceptor : acceptor → Bool
immutable relation inMajority : majority → Bool
immutable relation member : acceptor → majority → Bool
immutable relation containsPromise : promiseSet → acceptor → vote → Bool
immutable individual emptyPromises : promiseSet
immutable function insertPromise : promiseSet → acceptor → vote → promiseSet
immutable function choosePromiseValue : rm → ballot → ballot → promiseSet → vote

function rmState : rm → resourceState
function promised : rm → acceptor → ballot
function accepted : rm → acceptor → ballot
relation hasAccepted : rm → acceptor → Bool
function acceptedValue : rm → acceptor → vote

relation phase1aSent : rm → ballot → Bool
relation phase1bSent : rm → ballot → acceptor → ballot → Bool → vote → Bool
relation phase2aSent : rm → ballot → vote → Bool
relation phase2bSent : rm → ballot → acceptor → vote → Bool
individual commitSent : Bool
individual abortSent : Bool

#gen_state

assumption [NaturalBallots] ∀ b : ballot, 0 ≤ number b
assumption [DistinctBallots] ∀ b c : ballot, number b = number c → b = c
assumption [ZeroBallot] number zeroBallot = 0
assumption [MajorityMembers]
  ∀ (a : acceptor) (m : majority), member a m → inAcceptor a ∧ inMajority m
assumption [MajorityIntersection]
  ∀ m n : majority, inMajority m → inMajority n →
    ∃ a : acceptor, member a m ∧ member a n

-- A nonempty set of tied maximal messages determines the source CHOOSE.
-- The instance number, current ballot and maximal prior ballot are common
-- to its records. Set membership holds their remaining acc and val fields.
assumption [EmptyPromises]
  ∀ (a : acceptor) (v : vote), ¬ containsPromise emptyPromises a v
assumption [InsertPromise]
  ∀ (s : promiseSet) (a a' : acceptor) (v v' : vote),
    containsPromise (insertPromise s a v) a' v' ↔
      (a = a' ∧ v = v') ∨ containsPromise s a' v'
assumption [ExtensionalPromises]
  ∀ s t : promiseSet,
    (∀ (a : acceptor) (v : vote), containsPromise s a v ↔ containsPromise t a v) →
    s = t
assumption [ChoosePromise]
  ∀ (r : rm) (b p : ballot) (s : promiseSet),
    (∃ (a : acceptor) (v : vote), containsPromise s a v) →
    ∃ a : acceptor, containsPromise s a (choosePromiseValue r b p s)

after_init {
  rmState R := Working
  promised R A := zeroBallot
  accepted R A := zeroBallot
  hasAccepted R A := false
  acceptedValue R A := NoVote
  phase1aSent R B := false
  phase1bSent R B A P H V := false
  phase2aSent R B V := false
  phase2bSent R B A V := false
  commitSent := false
  abortSent := false
}

action RMPrepare (r : rm) {
  require inRM r
  require rmState r = Working
  rmState r := RMPrepared
  phase2aSent r zeroBallot Prepared := true
}

action RMChooseToAbort (r : rm) {
  require inRM r
  require rmState r = Working
  rmState r := RMAborted
  phase2aSent r zeroBallot Aborted := true
}

action RMRcvCommitMsg (r : rm) {
  require inRM r
  require commitSent
  rmState r := Committed
}

action RMRcvAbortMsg (r : rm) {
  require inRM r
  require abortSent
  rmState r := RMAborted
}

action Phase1a (b : ballot) (r : rm) {
  require inRM r
  require b ≠ zeroBallot
  phase1aSent r b := true
}

-- The no-vote case represents maxbal = -1. Otherwise a maximal member of
-- all phase1b records for this instance, promise and majority supplies val.
action Phase2a (b : ballot) (r : rm) (m : majority) (v : vote) {
  require inRM r ∧ inMajority m
  require b ≠ zeroBallot
  require ∀ x : vote, ¬ phase2aSent r b x
  require ∀ a : acceptor, member a m →
    ∃ (p : ballot) (h : Bool) (x : vote), phase1bSent r b a p h x
  require
    (v = Aborted ∧ ∀ (a : acceptor) (p : ballot) (x : vote),
      member a m → ¬ phase1bSent r b a p true x) ∨
    (∃ (p : ballot) (s : promiseSet),
      (∀ (a : acceptor) (x : vote), containsPromise s a x ↔
        (member a m ∧ phase1bSent r b a p true x)) ∧
      (∃ a : acceptor, containsPromise s a v) ∧
      v = choosePromiseValue r b p s ∧
      (∀ (a' : acceptor) (p' : ballot) (x : vote),
        member a' m → phase1bSent r b a' p' true x → number p' ≤ number p))
  phase2aSent r b v := true
}

ghost relation Decided (r : rm) (v : vote) :=
  ∃ (b : ballot) (m : majority), inMajority m ∧
    ∀ a : acceptor, member a m → phase2bSent r b a v

action DecideCommit {
  require ∀ r : rm, inRM r → Decided r Prepared
  commitSent := true
}

action DecideAbort {
  require ∃ r : rm, inRM r ∧ Decided r Aborted
  abortSent := true
}

action Phase1b (a : acceptor) (r : rm) (b : ballot) {
  require inAcceptor a ∧ inRM r
  require phase1aSent r b
  require number (promised r a) < number b
  promised r a := b
  phase1bSent r b a (accepted r a) (hasAccepted r a) (acceptedValue r a) := true
}

action Phase2b (a : acceptor) (r : rm) (b : ballot) (v : vote) {
  require inAcceptor a ∧ inRM r
  require phase2aSent r b v
  require number (promised r a) ≤ number b
  promised r a := b
  accepted r a := b
  hasAccepted r a := true
  acceptedValue r a := v
  phase2bSent r b a v := true
}

-- The remaining parts of PCTypeOK are enforced by the types of the fields.
ghost relation PCTypeOK :=
  (∀ (r : rm) (b : ballot), phase1aSent r b → inRM r ∧ b ≠ zeroBallot) ∧
  (∀ (r : rm) (b : ballot) (a : acceptor) (p : ballot) (h : Bool) (v : vote),
    phase1bSent r b a p h v → inRM r ∧ inAcceptor a) ∧
  (∀ (r : rm) (b : ballot) (v : vote), phase2aSent r b v → inRM r ∧ v ≠ NoVote) ∧
  (∀ (r : rm) (b : ballot) (a : acceptor) (v : vote),
    phase2bSent r b a v → inRM r ∧ inAcceptor a ∧ v ≠ NoVote)

-- PCSpec => PCTypeOK evaluates PCTypeOK at time zero.
temporal [TypeOK_Init] ⌜ PCTypeOK ⌝

-- PaxosCommit declares no safety clause: its only obligation is the temporal
-- goal TypeOK_Init (PCTypeOK at time zero), which follows from the initial
-- state alone. The baseline is a formality; it keeps one cheap clause.
-- Phase1a is the only action that sets phase1aSent, and it requires inRM r
-- (the first conjunct of PCTypeOK).
invariant [phase1a_inRM] ∀ (r : rm) (b : ballot), phase1aSent r b → inRM r
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-commit/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [TypeOK_Init]
  tclear * - hInit
  unveil_temporal
  all_goals grind

end TransactionCommitPaxosCommit
