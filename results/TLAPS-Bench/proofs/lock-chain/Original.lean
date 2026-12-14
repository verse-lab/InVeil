import VeilRefinement
import VeilChain

/-!
# Mutual exclusion for two processes

An available lock has value 1. The action `l1` takes it and enters the critical
section. A process holds the lock until it executes `l2`. The safety property
`LockInv` rules out two simultaneous holders.
-/

veil module LocksAuxiliaryVarsLock

enum proc = {Proc1, Proc2}
-- The PlusCal labels of process `proc`.
enum pcT = {PcL0, PcL1, PcCs, PcL2}

function pc : proc → pcT
individual lock : Int

#gen_state

-- `lockcs(i) == pc[i] \in {"cs", "l2"}`
ghost relation lockcs (i : proc) := pc i = PcCs ∨ pc i = PcL2

after_init {
  lock := (1 : Int)
  pc S := PcL0
}

action l0 (self : proc) {
  require pc self = PcL0
  pc self := PcL1
}

action l1 (self : proc) {
  require pc self = PcL1
  require lock = 1
  lock := (0 : Int)
  pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcL2
}

action l2 (self : proc) {
  require pc self = PcL2
  lock := (1 : Int)
  pc self := PcL0
}

-- `LockInv`
safety [LockInv]
  (∀ i j, i ≠ j → ¬ (lockcs i ∧ lockcs j)) ∧
  ((∃ p, lockcs p) → lock = 0)

/-! ## Strengthening the safety property -/

-- Representation: the lock is only ever 0 or 1 (init sets 1, l1 sets 0, l2 sets 1).
invariant [lock_range] lock = (0 : Int) ∨ lock = (1 : Int)

-- Argument: a process in the critical region (cs or l2) forces lock = 0.
-- Per-process form of LockInv's second conjunct; l1 sets lock := 0 as it enters.
invariant [holder_lock_zero] ∀ P, lockcs P → lock = (0 : Int)

-- Argument: lock = 0 only while some process is in the critical region
-- (converse of holder_lock_zero; l2 resets lock := 1 as it leaves).
invariant [lock_zero_has_holder] lock = (0 : Int) → ∃ P, lockcs P

-- Argument: per-pair mutual exclusion (LockInv's first conjunct, implication form).
invariant [mutex] ∀ I J, I ≠ J → lockcs I → ¬ lockcs J

#gen_spec

-- Generate a Lean theorem for each VC with a proof term. Register VCs discharged
-- by trusted lean-smt answers as axioms. Assemble HeadCorrect to prove
-- that every reachable state of this model satisfies the full invariant.
#inveil_gen_theorems (certificate := HeadCorrect)

end LocksAuxiliaryVarsLock
