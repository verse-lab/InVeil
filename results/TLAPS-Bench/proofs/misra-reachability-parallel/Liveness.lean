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

/-! Parallel reachability from the ParReachProofs model. -/
veil module MisraParReach

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type node
type worker
enum pcT = {PcA, PcB, PcC, PcDone}

immutable relation succ : node → node → Bool
immutable individual root : node
immutable relation reachable : node → Bool
immutable function distance : node → Nat

relation marked : node → Bool
relation vroot : node → Bool
function pc : worker → pcT
function u : worker → node
relation toVroot : worker → node → Bool

#gen_state

assumption [root_reachable] reachable root
assumption [reachability_closed] ∀ x y, reachable x → succ x y → reachable y
assumption [reachable_from_predecessor]
  ∀ y, reachable y → y ≠ root →
    ∃ x, reachable x ∧ succ x y ∧ distance x < distance y

after_init {
  marked N := false
  vroot N := N = root
  u P := root
  toVroot P N := false
  pc P := PcA
}

action aSelect (p : worker) (v : node) {
  require pc p = PcA
  require vroot v
  u p := v
  pc p := PcB
}

action aDone (p : worker) {
  require pc p = PcA
  require ∀ v, ¬ vroot v
  pc p := PcDone
}

action b (p : worker) {
  require pc p = PcB
  let v := u p
  if ¬ marked v then
    marked v := true
    toVroot p N := succ v N
    pc p := PcC
  else
    vroot v := false
    pc p := PcA
}

action cAdd (p : worker) (v : node) {
  require pc p = PcC
  require toVroot p v
  vroot v := true
  toVroot p v := false
}

action cDone (p : worker) {
  require pc p = PcC
  require ∀ v, ¬ toVroot p v
  pc p := PcA
}

action stutter { pure () }

ghost relation projectedRoot (n : node) := vroot n ∨ ∃ p : worker, toVroot p n
ghost relation projectedDone := ∀ p : worker, pc p = PcDone

ghost relation reachabilityStep (oldMarked oldRoot : node → Bool) (oldDone : Bool) :=
  ((∀ n, (marked n ↔ oldMarked n) ∧ (projectedRoot n ↔ oldRoot n)) ∧
    (projectedDone ↔ oldDone)) ∨
  (¬ oldDone ∧
    ((projectedDone ∧ (∀ n, ¬ oldRoot n ∧ ¬ projectedRoot n ∧ (marked n ↔ oldMarked n))) ∨
     (¬ projectedDone ∧ ∃ v : node, oldRoot v ∧
       ((¬ oldMarked v ∧ (∀ n, (marked n ↔ oldMarked n ∨ n = v) ∧
                               (projectedRoot n ↔ oldRoot n ∨ succ v n))) ∨
        (oldMarked v ∧ (∀ n, (marked n ↔ oldMarked n) ∧
                             (projectedRoot n ↔ oldRoot n ∧ n ≠ v)))))))

temporal (only := verify) [Refinement]
  (⌜ ∃ count : Nat, ∃ index : worker → Nat,
      (∀ p : worker, index p < count) ∧
      (∀ p q : worker, index p = index q → p = q) ⌝ ∧
  (∀ p : worker, 𝒲ℱ (aSelect p · ∨ aDone p ∨ b p ∨ cAdd p · ∨ cDone p))) →
  (⌜ ¬ projectedDone ∧ (∀ n : node, ¬ marked n ∧ (projectedRoot n ↔ n = root)) ⌝ ∧
  ∀ oldMarked : node → Bool, ∀ oldRoot : node → Bool, ∀ oldDone : Bool,
    □ (⌜ (∀ n : node, (marked n ↔ oldMarked n) ∧ (projectedRoot n ↔ oldRoot n)) ∧
         (projectedDone ↔ oldDone) ⌝ →
      ◯ ⌜ reachabilityStep oldMarked oldRoot oldDone ⌝))

-- Helper invariants for the temporal goal `Refinement` (the model declares no safety clause).

-- Representation: a worker holds pending successors (`toVroot`) only in its PcC phase.
-- Needed by the `b` (unmarked) step: the acting worker (PcB) has no pending successors,
-- so the projected root grows by exactly `succ v`; and by `aDone`: when every worker is
-- done, no worker has pending successors, so the projected root is empty.
invariant [toVroot_only_in_c] toVroot P N → pc P = PcC

-- Argument: a worker about to process `u p` either finds it marked or finds it still in
-- `vroot` (a node leaves `vroot` only once marked, and marks are never removed).
-- Needed by the `b` (unmarked) step: the processed node is in the projected root.
invariant [selected_marked_or_root] pc P = PcB → marked (u P) ∨ vroot (u P)
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/misra-reachability-parallel/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Refinement]
  set_option veil.temporal.moduleAtoms true in
    tintro hPrem
    tclear hPrem
    tsplit_ands
    · tclear * - hInit
      unveil_temporal
      all_goals (have hd := hInit.2.2.1 (default : worker); grind)
    · tintro oldMarked oldRoot oldDone
      tclear * - hNext hInv
      tmonotone
      unveil_temporal
      obtain ⟨hI1, hI2⟩ := hInv
      obtain ⟨hOld, hOldDone⟩ := h
      rcases hNext with ⟨p, v, hpc, hv, hm, hvr, hpc', hu', htv⟩ | ⟨p, hpc, hnv, hm, hvr, hpc', hu', htv⟩ | ⟨p, hpc, hb⟩ | ⟨p, v, hpc, htvp, hm, hvr, hpc', hu', htv⟩ | ⟨p, hpc, hnt, hm, hvr, hpc', hu', htv⟩ | ⟨hm, hvr, hpc', hu', htv⟩
      · -- aSelect: stutter
        left
        grind
      · -- aDone
        by_cases hd : ∀ q, s'.pc q = PcDone
        · right
          refine ⟨?_, Or.inl ⟨hd, fun n => ⟨?_, ?_, ?_⟩⟩⟩
          all_goals grind
        · left
          grind
      · -- b
        by_cases hmk : s.marked (s.u p) = true
        · rw [if_neg (not_not_intro hmk)] at hb
          obtain ⟨hm, hvr, hpc', hu', htv⟩ := hb
          by_cases hr : s.vroot (s.u p) = true ∧ ¬ ∃ q, s.toVroot q (s.u p) = true
          · right
            refine ⟨?_, Or.inr ⟨?_, s.u p, ?_, Or.inr ⟨?_, fun n => ⟨?_, ?_⟩⟩⟩⟩
            all_goals grind
          · left
            grind
        · rw [if_pos hmk] at hb
          obtain ⟨hm, hvr, hpc', hu', htv⟩ := hb
          right
          refine ⟨?_, Or.inr ⟨?_, s.u p, ?_, Or.inl ⟨?_, fun n => ⟨?_, ?_⟩⟩⟩⟩
          · grind
          · grind
          · grind
          · grind
          · grind
          · constructor
            · rintro (h1 | ⟨q, h1⟩)
              · grind
              · have e5 := htv q n
                grind
            · intro h1
              have e2 := htv p n
              rcases h1 with h1 | h1
              · have e3 := (hOld n).2
                rw [← e3] at h1
                rcases h1 with h1 | ⟨q, h1⟩
                · grind
                · have e5 := htv q n
                  have e6 := hI1 q n
                  grind
              · grind
      · -- cAdd: stutter
        left
        grind
      · -- cDone: stutter
        left
        grind
      · -- stutter
        left
        grind

end MisraParReach
