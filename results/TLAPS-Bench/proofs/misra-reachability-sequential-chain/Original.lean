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

/-! Translation of `ReachableProofs/Reachable.tla` (the
    PlusCal model) and `ReachableProofs/Reachability.tla` (`ExistsPath`,
    `ReachableFrom`), re-exported by `ReachableProofsDefs.tla`, and the
    theorem `Spec => []((pc = "Done") => (marked = Reachable))` of
    `ReachableProofs.tla`.

    A natural-valued rank witnesses that every reachable nonroot node has
    a finite path from Root. The rank is immutable and has no effect on
    the transitions. See ReachabilityEncoding.lean for exactness. -/

veil module MisraReachable

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
-- PlusCal labels; `pc = "a"` and `pc = "Done"`.
enum pcT = {PcA, PcDone}

-- CONSTANTS Nodes, Succ, Root; Succ \in [Nodes -> SUBSET Nodes] and
-- Root \in Nodes hold by sort.
immutable relation succ : node → node → Bool
immutable individual root : node
immutable relation reachable : node → Bool
immutable function distance : node → Nat

relation marked : node → Bool
relation vroot : node → Bool
individual pc : pcT

#gen_state

assumption [root_reachable] reachable root
assumption [reachability_closed] ∀ x y, reachable x → succ x y → reachable y
assumption [reachable_from_predecessor]
  ∀ y, reachable y → y ≠ root →
    ∃ x, reachable x ∧ succ x y ∧ distance x < distance y

after_init {
  marked N := false
  vroot N := N = root
  pc := PcA
}

-- Label `a`, `vroot /= {}` branch, with `\E v \in vroot`.
action aStep (v : node) {
  require pc = PcA
  require vroot v
  if ¬ marked v then
    marked v := true
    vroot N := vroot N ∨ succ v N
  else
    vroot v := false
  pc := PcA
}

-- Label `a`, `vroot = {}` branch.
action aDone {
  require pc = PcA
  require ∀ v, ¬ vroot v
  pc := PcDone
}

-- (pc = "Done") => (marked = Reachable), with
-- Reachable == {n \in Nodes : \E m \in {Root} : ExistsPath(m, n)}
safety [DoneMarkedReachable]
  pc = PcDone → ∀ n, (marked n ↔ reachable n)

-- The build's draft invariant
-- Supporting clauses for Misra's reachability marking (target v0).

-- aStep marks only a node taken from vroot, and vroot holds only reachable nodes.
invariant [marked_reachable] ∀ N, marked N → reachable N
-- aStep adds to vroot only successors of a vroot (hence reachable) node; reachability_closed.
invariant [vroot_reachable] ∀ N, vroot N → reachable N
-- Marking v puts all of v's successors into vroot; a node leaves vroot only once marked.
invariant [marked_closed] ∀ X Y, marked X → succ X Y → marked Y ∨ vroot Y
-- The root starts in vroot and leaves it only once marked.
invariant [root_covered] marked root ∨ vroot root
-- aDone fires only on an empty vroot, and no action runs after it.
invariant [done_vroot_empty] pc = PcDone → ∀ N, ¬ vroot N

-- Safety follows in one state: with vroot empty, marked is succ-closed and holds root, so every
-- reachable node is marked by strong induction on `distance` (reachable_from_predecessor).
-- The derivation goal needs that induction (hand proof); the per-action goals then come for free.
derive [DoneMarkedReachable] from [marked_reachable, marked_closed, root_covered, done_vroot_empty]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem DoneMarkedReachable_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pcT __veil_f) (State.Label.toCodomain node pcT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pcT __veil_f)
          (State.Label.toCodomain node pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@marked_reachable ρ σ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@marked_closed ρ σ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
              σ_sub ρ_sub th st) →
            (@root_covered ρ σ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@done_vroot_empty ρ σ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@DoneMarkedReachable ρ σ node node_dec_eq node_inhabited pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [marked_reachable, marked_closed, root_covered, done_vroot_empty]
  obtain ⟨hroot, _, hpred⟩ := has
  intro hpc n
  have hv := h_done_vroot_empty hpc
  have hrm : st.marked th.root = true := by
    rcases h_root_covered with h | h
    · exact h
    · rw [hv] at h; exact absurd h (by simp)
  have key : ∀ k, ∀ y, th.distance y = k → th.reachable y = true → st.marked y = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hy hr
      by_cases h : y = th.root
      · subst h; exact hrm
      · obtain ⟨x, hxr, hxs, hlt⟩ := hpred y hr h
        have hxm := ih (th.distance x) (by omega) x rfl hxr
        rcases h_marked_closed x y hxm hxs with h' | h'
        · exact h'
        · rw [hv] at h'; exact absurd h' (by simp)
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact h_marked_reachable n
  · intro hr; exact key _ n rfl hr
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/misra-reachability-sequential-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MisraReachable
