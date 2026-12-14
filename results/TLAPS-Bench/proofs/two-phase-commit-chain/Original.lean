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

/-! Revised translation of `TwoPhase_proof.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/

veil module TwoPhase

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type rm

enum rmStateT = {Working, Prepared, Committed, Aborted}
enum tmStateT = {TmInit, TmCommitted, TmAborted}

function rmState : rm → rmStateT
individual tmState : tmStateT
relation tmPrepared : rm → Bool
relation msgPrepared : rm → Bool
individual msgCommit : Bool
individual msgAbort : Bool

#gen_state

-- TPInit
after_init {
  rmState R := Working
  tmState := TmInit
  tmPrepared R := false
  msgPrepared R := false
  msgCommit := false
  msgAbort := false
}

-- TMRcvPrepared(rm)
action TMRcvPrepared (r : rm) {
  require tmState = TmInit
  require msgPrepared r
  tmPrepared r := true
}

-- TMCommit
action TMCommit {
  require tmState = TmInit
  require ∀ s, tmPrepared s
  tmState := TmCommitted
  msgCommit := true
}

-- TMAbort
action TMAbort {
  require tmState = TmInit
  tmState := TmAborted
  msgAbort := true
}

-- RMPrepare(rm)
action RMPrepare (r : rm) {
  require rmState r = Working
  rmState r := Prepared
  msgPrepared r := true
}

-- RMChooseToAbort(rm)
action RMChooseToAbort (r : rm) {
  require rmState r = Working
  rmState r := Aborted
}

-- RMRcvCommitMsg(rm)
action RMRcvCommitMsg (r : rm) {
  require msgCommit
  rmState r := Committed
}

-- RMRcvAbortMsg(rm)
action RMRcvAbortMsg (r : rm) {
  require msgAbort
  rmState r := Aborted
}

-- `Consistency == TPSpec => []TC!TCConsistent`. (`TypeCorrect`'s `TPTypeOK`
-- is entirely sort facts here.)
safety [TCConsistent]
  ¬ (rmState R1 = Aborted ∧ rmState R2 = Committed)

-- The build's draft invariant
-- RMPrepare sends msgPrepared r and leaves r Prepared; no action returns an RM to Working.
invariant [prep_msg_not_working] msgPrepared R → rmState R ≠ Working

-- TMRcvPrepared requires msgPrepared r; msgPrepared is never reset.
invariant [tm_prep_msg] tmPrepared R → msgPrepared R

-- TMCommit sets msgCommit and tmState := TmCommitted together; TMAbort requires TmInit.
invariant [commit_tm] msgCommit → tmState = TmCommitted

-- TMAbort sets msgAbort and tmState := TmAborted together; TMCommit requires TmInit.
invariant [abort_tm] msgAbort → tmState = TmAborted

-- TMCommit requires every tmPrepared; tmPrepared is never reset.
invariant [committed_all_prep] tmState = TmCommitted → tmPrepared R

-- RMRcvCommitMsg requires msgCommit; msgCommit is never reset.
invariant [rm_committed_msg] rmState R = Committed → msgCommit

-- An RM aborts on its own only while Working (before sending msgPrepared),
-- otherwise only after msgAbort (RMRcvAbortMsg).
invariant [rm_aborted] rmState R = Aborted → msgAbort ∨ ¬ msgPrepared R
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/two-phase-commit-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TwoPhase
