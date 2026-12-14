import VeilRefinement.Frontend

/-! Revised translation of `TwoPhase_proof.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/
veil module TwoPhase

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TwoPhase
