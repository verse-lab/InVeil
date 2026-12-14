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

/-! Translation of hybrid reliable broadcast.
    The state transition system is shared by the safety and temporal goals. -/
veil module IvyReliableBroadcast

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
type quorumA
type quorumB

immutable individual nodeCount : Nat
immutable function nodeIndex : node → Nat

immutable relation memberA : node → quorumA → Bool
immutable relation memberB : node → quorumB → Bool
immutable relation faultA : node → Bool
immutable relation faultC : node → Bool
immutable relation faultS : node → Bool
immutable relation faultI : node → Bool
immutable relation rcvInit : node → Bool

relation accept : node → Bool
relation sentMsg : node → node → Bool
relation rcvMsg : node → node → Bool

#gen_state

-- NodeFinite: the node sort injects into a bounded interval.
assumption [node_index_bounded] ∀ n : node, nodeIndex n < nodeCount
assumption [node_index_injective]
  ∀ n m : node, nodeIndex n = nodeIndex m → n = m

-- The source's quorum and fault assumptions. Veil sorts are nonempty.
assumption [correct_b_quorum]
  ∃ B, ∀ N, memberB N B →
    ¬ faultC N ∧ ¬ faultI N ∧ ¬ faultS N ∧ ¬ faultA N
assumption [a_quorum_has_obedient_node]
  ∀ A, ∃ N, memberA N A ∧ ¬ faultS N ∧ ¬ faultA N
assumption [b_quorum_contains_symmetric_a_quorum]
  ∀ B, ∃ A, ∀ N, memberA N A →
    memberB N B ∧ ¬ faultI N ∧ ¬ faultA N
assumption [fault_c_i_disjoint] ∀ N, ¬ (faultC N ∧ faultI N)
assumption [fault_c_s_disjoint] ∀ N, ¬ (faultC N ∧ faultS N)
assumption [fault_c_a_disjoint] ∀ N, ¬ (faultC N ∧ faultA N)
assumption [fault_i_s_disjoint] ∀ N, ¬ (faultI N ∧ faultS N)
assumption [fault_i_a_disjoint] ∀ N, ¬ (faultI N ∧ faultA N)
assumption [fault_s_a_disjoint] ∀ N, ¬ (faultS N ∧ faultA N)

after_init {
  accept N := false
  sentMsg S D := false
  rcvMsg S D := false
}

action ReceiveInit (n : node) {
  require rcvInit n
  sentMsg n D := true
}

-- The quorum tests use the post-receive column. The only newly true entry
-- is (s,n), hence the explicit SRC = s disjunct in both tests.
action ReceiveMsg (n : node) (s : node) {
  require sentMsg s n
  rcvMsg s n := true
  if ∃ B, ∀ SRC, memberB SRC B → (SRC = s ∨ rcvMsg SRC n) then
    accept n := true
  if ∃ A, ∀ SRC, memberA SRC A → (SRC = s ∨ rcvMsg SRC n) then
    sentMsg n D := true
}

action ReceiveMsgC (n : node) (s : node) (send : Bool) {
  require faultC n
  require sentMsg s n
  rcvMsg s n := true
  if ∃ B, ∀ SRC, memberB SRC B → (SRC = s ∨ rcvMsg SRC n) then
    accept n := true
  if send ∧ (∃ A, ∀ SRC, memberA SRC A → (SRC = s ∨ rcvMsg SRC n)) then
    sentMsg n D := true
}

action ReceiveInitI (n : node) {
  require faultI n
  require rcvInit n
  let newRow : (node → Bool) :| ∀ D, sentMsg n D → newRow D
  sentMsg n D := newRow D
}

action ReceiveMsgI (n : node) (s : node) {
  require faultI n
  require sentMsg s n
  let newRow : (node → Bool) :|
    ((∃ A, ∀ SRC, memberA SRC A → (SRC = s ∨ rcvMsg SRC n)) →
      (∀ D, sentMsg n D → newRow D)) ∧
    (¬ (∃ A, ∀ SRC, memberA SRC A → (SRC = s ∨ rcvMsg SRC n)) →
      (∀ D, newRow D = sentMsg n D))
  rcvMsg s n := true
  if ∃ B, ∀ SRC, memberB SRC B → (SRC = s ∨ rcvMsg SRC n) then
    accept n := true
  sentMsg n D := newRow D
}

action FaultySendS (n : node) {
  require faultS n
  sentMsg n D := true
}

action FaultyStateSA (n : node) {
  require faultS n ∨ faultA n
  accept n := *
  rcvMsg S n := *
}

action FaultySendA (n : node) {
  require faultA n
  let newRow : (node → Bool) :| ∀ D, sentMsg n D → newRow D
  sentMsg n D := newRow D
}

safety [Unforgeability]
  (∃ N, ¬ faultS N ∧ ¬ faultA N ∧ accept N) →
  (∃ M, ¬ faultS M ∧ ¬ faultA M ∧ rcvInit M)

ghost relation Correct (n : node) :=
  ¬ faultC n ∧ ¬ faultI n ∧ ¬ faultS n ∧ ¬ faultA n

ghost relation Obedient (n : node) := ¬ faultS n ∧ ¬ faultA n

ghost relation NonstutteringInit (n : node) :=
  Correct n ∧ rcvInit n ∧ ∃ dst, ¬ sentMsg n dst

-- Check the post-receive quorum in the pre-state, including the received message.
ghost relation NonstutteringMsg (n : node) (s : node) :=
  Correct n ∧ sentMsg s n ∧
    (¬ rcvMsg s n ∨
      (¬ accept n ∧ ∃ b, ∀ src, memberB src b → (src = s ∨ rcvMsg src n)) ∨
      ((∃ dst, ¬ sentMsg n dst) ∧
        ∃ a, ∀ src, memberA src a → (src = s ∨ rcvMsg src n)))

action stutter { pure () }

-- TLA+ weak fairness counts only a step changing vars. Both receive actions
-- can execute again after reaching a fixed point, so require a change as well.
temporal [Correctness]
  ((∀ n : node, 𝒲ℱ (⌜ NonstutteringInit n ⌝ ∧ ReceiveInit n)) ∧
    (∀ n : node, ∀ s : node, 𝒲ℱ (⌜ NonstutteringMsg n s ⌝ ∧ ReceiveMsg n s))) →
  (⌜ ∀ n : node, Obedient n → rcvInit n ⌝ →
    ◇ ⌜ ∃ n : node, Correct n ∧ accept n ⌝)

temporal [Relay]
  ((∀ n : node, 𝒲ℱ (⌜ NonstutteringInit n ⌝ ∧ ReceiveInit n)) ∧
    (∀ n : node, ∀ s : node, 𝒲ℱ (⌜ NonstutteringMsg n s ⌝ ∧ ReceiveMsg n s))) →
  ((◇ ⌜ ∃ n : node, Obedient n ∧ accept n ⌝) →
    ◇ ⌜ ∀ n : node, Correct n → accept n ⌝)

-- lemma module FiniteCombine
section
theorem exists_cover_of_index {α : Type} (idx : α → Nat) (k : Nat)
    (hb : ∀ a, idx a < k) (hinj : ∀ a b, idx a = idx b → a = b) :
    ∃ l : List α, ∀ x, x ∈ l := by
  classical
  refine ⟨(List.range k).filterMap (fun i => if h : ∃ x, idx x = i then some (Classical.choose h) else none), ?_⟩
  intro x
  rw [List.mem_filterMap]
  refine ⟨idx x, List.mem_range.mpr (hb x), ?_⟩
  have h : ∃ y, idx y = idx x := ⟨x, rfl⟩
  rw [dif_pos h]
  have := hinj _ _ (Classical.choose_spec h)
  rw [this]

theorem ea_forall_of_index {σ α : Type} (idx : α → Nat) (k : Nat)
    (hb : ∀ a, idx a < k) (hinj : ∀ a b, idx a = idx b → a = b) (f : α → Lentil.pred σ) :
    (∀ x, ◇ □ (f x)) |-tl- (◇ □ ∀ x, (f x)) := by
  obtain ⟨l, hl⟩ := exists_cover_of_index idx k hb hinj
  have h1 : (∀ x, ◇ □ (f x)) |-tl- (⋀ x ∈ l, ◇ □ (f x)) := by
    rw [Lentil.bigwedge_forall_list]
    intro e i h x _
    exact h x
  have h2 : (⋀ x ∈ l, (f x)) |-tl- (∀ x, (f x)) := by
    rw [Lentil.bigwedge_forall_list]
    intro e i h x
    exact h x (hl x)
  intro e i h
  have D := congrFun (congrFun (Lentil.eventually_always_bigwedge_distrib f l) e) i
  exact Lentil.eventually_always_monotone h2 e i (Eq.mp D.symm (h1 e i h))

theorem ea_of_stable {σ : Type} (p : Lentil.pred σ) :
    (□ (p → ◯ p) ∧ ◇ p) |-tl- (◇ □ p) := by
  tstart hs he
  tadvance he
  tapply Lentil.now_weaken_to_eventually
  trewrite [Lentil.always_induction]
  tsplit_ands <;> tassumption
end

-- lemma module TemporalGlue
section
theorem ev_of_leads_to {σ : Type} (p q : Lentil.pred σ) :
    (◇ p ∧ (p ↝ q)) |-tl- (◇ q) := by
  intro e i ⟨⟨j, hj⟩, h2⟩
  obtain ⟨m, hm⟩ := h2 j hj
  exact ⟨j + m, by rw [← Nat.add_assoc]; exact hm⟩

theorem ea_of_always {σ : Type} (p : Lentil.pred σ) :
    (□ p) |-tl- (◇ □ p) := by
  intro e i h
  exact ⟨0, fun k => by simpa using h k⟩

theorem ea_and {σ : Type} (p q : Lentil.pred σ) :
    (◇ □ p ∧ ◇ □ q) |-tl- (◇ □ (p ∧ q)) := by
  intro e i ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
  refine ⟨j1 + j2, fun k => ⟨?_, ?_⟩⟩
  · rw [show i + (j1 + j2) + k = i + j1 + (j2 + k) by omega]; exact h1 _
  · rw [show i + (j1 + j2) + k = i + j2 + (j1 + k) by omega]; exact h2 _

theorem ev_of_ea {σ : Type} (p : Lentil.pred σ) :
    (◇ □ p) |-tl- (◇ p) := by
  intro e i ⟨j, h⟩
  exact ⟨j, h 0⟩

theorem ea_of_leads_to_stable {σ : Type} (p q : Lentil.pred σ) :
    (◇ p ∧ (p ↝ q) ∧ □ (q → ◯ q)) |-tl- (◇ □ q) := by
  intro e i ⟨hp, hl, hs⟩
  have hq := ev_of_leads_to p q e i ⟨hp, hl⟩
  exact ea_of_stable q e i ⟨hs, hq⟩
end

-- Baseline clauses for HybridReliableBroadcast (direct inference).
-- "Obedient" = ¬faultS ∧ ¬faultA; "symmetric" = ¬faultI ∧ ¬faultA.

-- Representation: an obedient receiver records a message only after its sender sent it.
-- rcvMsg is set only by ReceiveMsg* (guarded by sentMsg s n), and rewritten arbitrarily
-- only by FaultyStateSA, whose receiver is S- or A-faulty. sentMsg never shrinks.
invariant [obedient_rcv_sent] ¬ faultS N ∧ ¬ faultA N ∧ rcvMsg SRC N → sentMsg SRC N

-- Argument: an obedient sender has sent only after some obedient node received init.
-- ReceiveInit/ReceiveInitI need rcvInit of the sender; ReceiveMsg/C/I send through an
-- A-quorum, which has an obedient member whose message (obedient_rcv_sent) was sent.
invariant [obedient_sent_init]
  (∃ N D, ¬ faultS N ∧ ¬ faultA N ∧ sentMsg N D) →
  (∃ M, ¬ faultS M ∧ ¬ faultA M ∧ rcvInit M)

-- Temporal (Relay) helper: a symmetric node sends to all destinations or to none.
-- Only ReceiveInitI/ReceiveMsgI (faultI) and FaultySendA (faultA) send to a subset.
-- components: relay
invariant [symmetric_send_all] ¬ faultI N ∧ ¬ faultA N ∧ sentMsg N D1 → sentMsg N D2

-- Temporal (Relay) helper: an obedient node that accepted has received from a whole
-- B-quorum (accept is set only after the post-receive B-quorum test; obedient columns grow).
-- components: relay
invariant [obedient_accept_quorum]
  ¬ faultS N ∧ ¬ faultA N ∧ accept N → ∃ B, ∀ SRC, memberB SRC B → rcvMsg SRC N
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/hybrid-reliable-broadcast/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyReliableBroadcast
