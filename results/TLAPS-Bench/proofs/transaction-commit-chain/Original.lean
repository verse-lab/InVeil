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
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Translation of `TCommit_proof/TCommit.tla` (the model)
    and `TCommit_proofDefs.tla` (`Inv`). -/

veil module TransactionCommitTCommitProof

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type rm
immutable relation rmMember : rm → Bool

enum rmStateT = {Working, Prepared, Committed, Aborted, OtherRmState}

function rmState : rm → rmStateT

#gen_state

-- TCInit == rmState = [rm \in RM |-> "working"]
after_init {
  rmState R := Working
}

-- Prepare(rm)
action Prepare (r : rm) {
  require rmMember r
  require rmState r = Working
  rmState r := Prepared
}

-- Decide(rm), first disjunct: commit under `canCommit`.
action DecideCommit (r : rm) {
  require rmMember r
  require rmState r = Prepared
  require ∀ s, rmMember s → rmState s = Prepared ∨ rmState s = Committed
  rmState r := Committed
}

-- Decide(rm), second disjunct: abort under `notCommitted`.
action DecideAbort (r : rm) {
  require rmMember r
  require rmState r = Working ∨ rmState r = Prepared
  require ∀ s, rmMember s → rmState s ≠ Committed
  rmState r := Aborted
}

-- `Inv == TCTypeOK /\ TCConsistent`.
safety [Inv]
  (∀ r, rmMember r → rmState r ≠ OtherRmState) ∧
    (∀ r1 r2, rmMember r1 → rmMember r2 → ¬ (rmState r1 = Aborted ∧ rmState r2 = Committed))

-- The build's draft invariant
-- TypeOK conjunct of Inv, stated alone: actions only write Prepared/Committed/Aborted.
invariant [member_state_typed] ∀ R, rmMember R → rmState R ≠ OtherRmState

-- TCConsistent conjunct of Inv, stated alone.
invariant [no_abort_commit] ∀ R1 R2, rmMember R1 → rmMember R2 → ¬ (rmState R1 = Aborted ∧ rmState R2 = Committed)

-- Non-members never move: every action requires rmMember of its parameter.
invariant [nonmember_working] ∀ R, ¬ rmMember R → rmState R = Working

-- Once some member has committed, every member is Prepared or Committed
-- (DecideCommit's guard held then, and DecideAbort/Prepare cannot fire afterwards).
invariant [commit_all_prepared] ∀ R1 R2, rmMember R1 → rmMember R2 → rmState R1 = Committed → (rmState R2 = Prepared ∨ rmState R2 = Committed)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/transaction-commit-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TransactionCommitTCommitProof
