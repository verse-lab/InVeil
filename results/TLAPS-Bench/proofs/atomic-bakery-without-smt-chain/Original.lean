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

/-! Translation of `AtomicBakery/AtomicBakeryWithoutSMTModel.tla`
    and the `MutualExclusion` property of
    `AtomicBakery/AtomicBakeryWithoutSMTDefs.tla` (theorem `Safety` in
    `AtomicBakery/AtomicBakeryWithoutSMT.tla`).

    `CONSTANT P` with `ASSUME P \subseteq Nat` becomes the immutable predicate
    `inP : Nat → Bool`; process ids are compared with `>`, so they stay `Nat`.
    Veil action parameters must range over finitely enumerable types, so each
    `p<k>(self)` disjunct of `\E self \in P : p(self)` becomes a parameterless
    action that chooses `self` with `let self :| inP self ∧ pc self = …`. -/

veil module AtomicBakeryAtomicBakeryWithoutSMT

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- The PlusCal labels of process `p` (`p7` is the critical section).
enum pcT = {PcP1, PcP2, PcP3, PcP4, PcP5, PcP6, PcP7, PcP8, PcDone}

-- `CONSTANT P`, `ASSUME PsubsetNat == P \subseteq Nat` (a sort fact).
immutable relation inP : Nat → Bool

function num : Nat → Nat
relation flag : Nat → Bool
function pc : Nat → pcT
-- `unread : P -> SUBSET P`
relation unread : Nat → Nat → Bool
-- `max`, renamed to avoid Lean's `max`.
function maxOf : Nat → Nat
function nxt : Nat → Nat

#gen_state

after_init {
  num I := 0
  flag I := false
  -- `unread \in [P -> SUBSET P]`, `max \in [P -> Nat]`, `nxt \in [P -> P]`
  unread S I := *
  maxOf S := *
  nxt S := *
  assume ∀ s i, (inP s ∧ unread s i) → inP i
  assume ∀ s, inP s → inP (nxt s)
  pc S := PcP1
}

action p1 {
  let self :| inP self ∧ pc self = PcP1
  unread self I := decide (inP I ∧ I ≠ self)
  maxOf self := 0
  flag self := true
  pc self := PcP2
}

action p2 {
  let self :| inP self ∧ pc self = PcP2
  if i :| unread self i then
    unread self i := false
    if num i > maxOf self then
      maxOf self := num i
    pc self := PcP2
  else
    pc self := PcP3
}

action p3 {
  let self :| inP self ∧ pc self = PcP3
  num self := maxOf self + 1
  pc self := PcP4
}

action p4 {
  let self :| inP self ∧ pc self = PcP4
  flag self := false
  unread self I := decide (inP I ∧ I ≠ self)
  pc self := PcP5
}

-- `\E i \in unread[self] : nxt' = [nxt EXCEPT ![self] = i]` followed by the
-- guard `~ flag[nxt'[self]]`.
action p5 {
  let self :| inP self ∧ pc self = PcP5
  if i :| unread self i then
    nxt self := i
    require ¬ flag (nxt self)
    pc self := PcP6
  else
    pc self := PcP7
}

action p6 {
  let self :| inP self ∧ pc self = PcP6
  require num (nxt self) = 0 ∨
          (if self > nxt self then num (nxt self) > num self
           else num (nxt self) ≥ num self)
  unread self (nxt self) := false
  pc self := PcP5
}

action p7 {
  let self :| inP self ∧ pc self = PcP7
  pc self := PcP8
}

action p8 {
  let self :| inP self ∧ pc self = PcP8
  num self := 0
  pc self := PcP1
}

-- `MutualExclusion == \A i,j \in P : (i # j) => ~ (pc[i] = "p7" /\ pc[j] = "p7")`
safety [MutualExclusion]
  ∀ i j, (inP i ∧ inP j) → i ≠ j → ¬ (pc i = PcP7 ∧ pc j = PcP7)

-- The build's draft invariant
-- Draft invariant for the atomic bakery (v0), after the TLAPS proof's IInv.
-- After(J, I) ("J enters after I") is inlined in p56_after and p78_after:
--   pc J = p1
--   ∨ pc J = p2 ∧ (I ∈ unread J ∨ num I ≤ maxOf J)
--   ∨ pc J = p3 ∧ num I ≤ maxOf J
--   ∨ pc J ∈ {p4,p5,p6} ∧ ⟨num I, I⟩ ≺ ⟨num J, J⟩ ∧ (pc J ∈ {p5,p6} → I ∈ unread J)

-- Representation: no process is ever at the unused label PcDone (p6/p56_after needs it:
-- num J ≠ 0 must leave pc J ∈ {p4..p8}).
invariant [pc_not_done] pc I ≠ PcDone

-- Representation: a process holds a ticket exactly in p4..p8 (num I > 0 there).
invariant [num_zero_iff] num I = 0 ↔ (pc I = PcP1 ∨ pc I = PcP2 ∨ pc I = PcP3)

-- Representation: the doorway flag is raised exactly in p2..p4.
invariant [flag_iff] flag I ↔ (pc I = PcP2 ∨ pc I = PcP3 ∨ pc I = PcP4)

-- Argument: I waits at p6 on nxt I; once nxt I has read I in the doorway (or finished
-- reading), its running maximum already covers I's ticket.
invariant [p6_max] inP I → pc I = PcP6 →
  ((pc (nxt I) = PcP2 ∧ ¬ unread (nxt I) I) ∨ pc (nxt I) = PcP3) → num I ≤ maxOf (nxt I)

-- Argument: I in the wait loop has passed J (J no longer unread): J enters after I.
invariant [p56_after] inP I → (pc I = PcP5 ∨ pc I = PcP6) → inP J → J ≠ I → ¬ unread I J →
  (pc J = PcP1 ∨
   (pc J = PcP2 ∧ (unread J I ∨ num I ≤ maxOf J)) ∨
   (pc J = PcP3 ∧ num I ≤ maxOf J) ∨
   ((pc J = PcP4 ∨ pc J = PcP5 ∨ pc J = PcP6) ∧
    (num I < num J ∨ (num I = num J ∧ I < J)) ∧
    ((pc J = PcP5 ∨ pc J = PcP6) → unread J I)))

-- Argument: I in the critical section (p7) or exit (p8): every other J enters after I.
invariant [p78_after] inP I → (pc I = PcP7 ∨ pc I = PcP8) → inP J → J ≠ I →
  (pc J = PcP1 ∨
   (pc J = PcP2 ∧ (unread J I ∨ num I ≤ maxOf J)) ∨
   (pc J = PcP3 ∧ num I ≤ maxOf J) ∨
   ((pc J = PcP4 ∨ pc J = PcP5 ∨ pc J = PcP6) ∧
    (num I < num J ∨ (num I = num J ∧ I < J)) ∧
    ((pc J = PcP5 ∨ pc J = PcP6) → unread J I)))
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/atomic-bakery-without-smt-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end AtomicBakeryAtomicBakeryWithoutSMT
