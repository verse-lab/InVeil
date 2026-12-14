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
import VeilChain
import ShrinkVCPremises

/-! Translation of `Peterson/PetersonModel.tla` and the
    `MutualExclusion` property of `Peterson/PetersonDefs.tla` (theorem wrapper
    `Peterson/Peterson.tla`).

    `ProcSet == {0, 1}` becomes the two-constructor enum `proc`; `turn` ranges
    over the same enum because it is only ever assigned `0` (in `Init`) or
    `Not(self)`. `Not(i)` is inlined as `if i = Proc0 then Proc1 else Proc0`.
    The temporal goal translates the source weak fairness explicitly. -/
veil module PetersonPeterson

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum proc = {Proc0, Proc1}
-- The PlusCal labels of process `proc`.
enum pcT = {PcA0, PcA1, PcA2, PcA3a, PcA3b, PcCs, PcA4}

relation flag : proc → Bool
individual turn : proc
function pc : proc → pcT

#gen_state

after_init {
  flag I := false
  turn := Proc0
  pc S := PcA0
}

action a0 (self : proc) {
  require pc self = PcA0
  pc self := PcA1
}

action a1 (self : proc) {
  require pc self = PcA1
  flag self := true
  pc self := PcA2
}

action a2 (self : proc) {
  require pc self = PcA2
  turn := if self = Proc0 then Proc1 else Proc0
  pc self := PcA3a
}

action a3a (self : proc) {
  require pc self = PcA3a
  if flag (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3b
  else
    pc self := PcCs
}

action a3b (self : proc) {
  require pc self = PcA3b
  if turn = (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3a
  else
    pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcA4
}

action a4 (self : proc) {
  require pc self = PcA4
  flag self := false
  pc self := PcA0
}

-- `MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")`
safety [MutualExclusion]
  ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs)

-- `[Next]_vars` permits stuttering in every state.
action stutter { pure () }

-- Each split action changes the process's pc. Weak fairness of proc(i) is
-- continuous enabledness of their union implying infinitely many union steps.
-- PetersonDefs.tla reads pc[0] in Wait(i) for either i.
temporal [Liveness]
  (∀ i : proc, 𝒲ℱ (a0 i ∨ a1 i ∨ a2 i ∨ a3a i ∨ a3b i ∨ cs i ∨ a4 i)) →
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc0 = PcCs ⌝) ∧
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc1 = PcCs ⌝)

-- PtInv's second conjunct, split: each clause below is one conjunct of the source clause.
-- `Not(i)` is the model's `if i = Proc0 then Proc1 else Proc0`.
invariant [PtInv_flag]
  ∀ i : proc, flag i ↔ (pc i = PcA2 ∨ pc i = PcA3a ∨ pc i = PcA3b ∨ pc i = PcCs ∨ pc i = PcA4)

invariant [PtInv_excl]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4)

invariant [PtInv_turn]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    (pc (if i = Proc0 then Proc1 else Proc0) = PcA3a ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA3b) →
    turn = i

-- The model's safety property follows in one state from PtInv_excl at i = Proc0.
derive [MutualExclusion] from [PtInv_excl]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetRank
section
/-- Progress rank of process `p` towards its critical section, from `pc p` (`pp`), the other
process's `pc` (`pq`) and `turn` (`t`). 0 exactly at `pc p = PcCs`. -/
def rkOf {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (pp pq : pcT) (t : proc) : Nat :=
  if pp = PcCs then 0
  else if pp = PcA3a ∨ pp = PcA3b then
    (if t = p then (if pp = PcA3a then 2 else 1)
     else if pq = PcA2 then 3 else if pq = PcA1 then 4 else if pq = PcA0 then 5
     else if pq = PcA4 then 6 else if pq = PcCs then 7 else if pq = PcA3b then 8 else 9)
  else if pp = PcA2 then 11 else if pp = PcA1 then 12 else if pp = PcA0 then 13 else 14

/-- The process whose steps decrease `rkOf p` at rank `m`. -/
def hlpOf {proc : Type} [DecidableEq proc] [proc_EnumClass proc] (p : proc) (m : Nat) : proc :=
  if 3 ≤ m ∧ m ≤ 9 then (if p = Proc0 then Proc1 else Proc0) else p

theorem rkOf_zero {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (pp pq : pcT) (t : proc) : rkOf p pp pq t = 0 ↔ pp = PcCs := by
  unfold rkOf
  constructor
  · intro h
    by_contra hne
    simp only [hne, if_false] at h
    split_ifs at h <;> omega
  · intro h
    simp [h]
end

#shrink_vc_premises "results/ablation/ltl-library/proofs/peterson-ltl-no-proof-mode/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PetersonPeterson
