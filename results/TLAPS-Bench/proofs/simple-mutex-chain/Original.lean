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

/-! Translation of `SimpleMutex/SimpleMutexModel.tla` and the
    `MutualExclusion` property of `SimpleMutex/SimpleMutexDefs.tla` (theorem
    `Safety` in `SimpleMutex/SimpleMutex.tla`).

    `ProcSet == {0, 1}` becomes the two-constructor enum `proc`; `1 - self`
    is inlined as `if self = Proc0 then Proc1 else Proc0`. The `Terminating`
    disjunct of `Next` (all processes `"Done"` and `UNCHANGED vars`) is a
    stuttering step and is not modelled. -/

veil module SimpleMutexSimpleMutex

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum proc = {Proc0, Proc1}
-- The PlusCal labels of process `p`, plus the terminal `"Done"`.
enum pcT = {PcA, PcB, PcCs, PcDone}

relation trying : proc → Bool
function pc : proc → pcT

#gen_state

after_init {
  trying I := false
  pc S := PcA
}

action a (self : proc) {
  require pc self = PcA
  trying self := true
  pc self := PcB
}

action b (self : proc) {
  require pc self = PcB
  require ¬ trying (if self = Proc0 then Proc1 else Proc0)
  pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcDone
}

-- `MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")`
safety [MutualExclusion]
  ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs)

-- The build's draft invariant
-- A process past PcA has set its flag: `b` reads `¬ trying other` to conclude
-- that the other process is still at PcA.
invariant [trying_after_a] pc P ≠ PcA → trying P
-- The flag is set only by `a`, which leaves PcA, and pc never returns to PcA.
invariant [not_trying_at_a] pc P = PcA → ¬ trying P
-- A process in (or past) the critical section saw the other at PcA when it
-- entered; the other may reach PcB later but never PcCs, since the first
-- process's flag stays set.
invariant [cs_excludes_other] P ≠ Q → (pc P = PcCs ∨ pc P = PcDone) → (pc Q = PcA ∨ pc Q = PcB)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/simple-mutex-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end SimpleMutexSimpleMutex
