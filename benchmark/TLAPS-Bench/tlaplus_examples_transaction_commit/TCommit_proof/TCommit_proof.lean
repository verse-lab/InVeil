import VeilRefinement.Frontend

/-! Translation of `TCommit_proof/TCommit.tla` (the model)
    and `TCommit_proofDefs.tla` (`Inv`). -/
veil module TransactionCommitTCommitProofConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TransactionCommitTCommitProofConcrete
