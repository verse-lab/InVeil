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

/-! Translation of `ConsensusModel.tla`
    and `ConsensusDefs.tla` (`TypeOK`, `Inv`).

    `chosen` is a relation over the `value` sort, so `chosen \subseteq Value`
    is a sort fact. `IsFiniteSet(chosen)` is *not* a sort fact for a relation,
    but `IsFiniteSet(chosen) /\ Cardinality(chosen) \leq 1` is equivalent to
    "`chosen` has at most one element", which is what the clause states. -/
veil module ByzpaxosConsensus

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type value

relation chosen : value → Bool

#gen_state

-- `ASSUME ValueNonempty == Value # {}` (also implied by `type`'s `Inhabited`).
assumption [ValueNonempty] ∃ v : value, v = v

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == chosen = {} /\ \E v \in Value : chosen' = {v}
-- (named `Choose`: Veil reserves `Next`)
action Choose (v : value) {
  require ∀ w, ¬ chosen w
  chosen U := if U = v then true else false
}

-- `Inv == TypeOK /\ Cardinality(chosen) \leq 1`, with
-- `TypeOK == chosen \subseteq Value /\ IsFiniteSet(chosen)`.
safety [Inv]
  chosen V1 ∧ chosen V2 → V1 = V2

-- [Next]_vars permits stuttering everywhere. Choose always changes chosen.
action stutter { pure () }

temporal [Liveness]
  (𝒲ℱ Choose) → ◇ ⌜ ∃ v, chosen v ⌝

-- The Veil trace already satisfies Spec, on both sides of the equivalence.
temporal [LiveSpecEquals]
  (𝒲ℱ Choose) ↔ (□ ◇ ⟨Choose⟩ ∨ □ ◇ ⌜ ∃ v, chosen v ⌝)

-- Baseline clauses for ByzpaxosConsensus.
--
-- No clause beyond the model's own safety clause `Inv` (at most one value
-- chosen) is needed: `Inv` is inductive by itself. `after_init` chooses
-- nothing; `Choose v` requires that nothing is chosen and sets
-- `chosen = {v}`; `stutter` changes nothing.
--
-- The temporal proofs use no helper invariant from
-- `hInv`: `Enabled Choose ↔ nothing chosen` is a one-state fact proven there
-- with `unveil_temporal` (witness: `value` is inhabited).
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    -- From any state where nothing is chosen, weak fairness of Choose reaches a chosen value
    thave hProgress : ⌜ ¬ ∃ v, chosen v ⌝ ↝ ⌜ ∃ v, chosen v ⌝ by
      tclear hInit hInv
      trevert hNext hFair
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      all_goals tmonotone
      all_goals unveil_temporal
      -- a step keeps "nothing chosen" or reaches "something chosen"
      · grind
      -- `Choose w` chooses `w`
      · exact ⟨w, by grind⟩
      -- `Choose` is enabled while nothing is chosen (`value` is inhabited)
      · grind
    -- Initially nothing is chosen
    thave hStart : ⌜ ¬ ∃ v, chosen v ⌝ by
      tclear * - hInit
      unveil_temporal
      grind
    tunfold Lentil.leads_to at hProgress
    treplace hProgress := Lentil.always_weaken hProgress
    tapply hProgress hStart

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [LiveSpecEquals]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hNext hInv
    -- Choose is enabled exactly when nothing is chosen
    thave hEn1 : ¬ ⌜ ∃ v, chosen v ⌝ ⇒ Enabled Choose by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    thave hEn2 : Enabled Choose ⇒ ¬ ⌜ ∃ v, chosen v ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    trewrite [Lentil.wf_as_implies]
    tconstructor
    · tintro hWF
      tby_cases hQ : □ ◇ ⌜ ∃ v, chosen v ⌝
      · tright
        tassumption
      · tleft
        tapply hWF
        trewrite [Lentil.not_always] at hQ
        trewrite [Lentil.not_eventually] at hQ
        tmap hQ using hEn1
        tassumption
    · trintro (hA | hQ) hE
      · tassumption
      · texfalso
        tmap hE using hEn2
        trewrite [← Lentil.not_eventually] at hE
        trewrite [← Lentil.not_always] at hE
        tcontradiction

end ByzpaxosConsensus
