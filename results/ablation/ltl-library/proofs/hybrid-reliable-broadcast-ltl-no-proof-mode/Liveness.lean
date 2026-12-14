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

-- lemma module HrbCore
section
theorem hrb_mono_le {P : Nat → Prop} (h : ∀ k, P k → P (k + 1)) {a b : Nat} (hab : a ≤ b)
    (ha : P a) : P b := by
  induction hab with
  | refl => exact ha
  | step _ ih => exact h _ ih

/-- Finitely many (by an injective bounded index) eventually-stable facts hold together at some time. -/
theorem hrb_common_bound {α : Type} (idx : α → Nat) (N : Nat)
    (hb : ∀ x, idx x < N) (hinj : ∀ x y, idx x = idx y → x = y)
    (P : α → Nat → Prop) (hmono : ∀ x k, P x k → P x (k + 1))
    (hex : ∀ x, ∃ k, P x k) : ∃ K, ∀ x, P x K := by
  have key : ∀ m, ∃ K, ∀ x, idx x < m → P x K := by
    intro m
    induction m with
    | zero => exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases hm : ∃ y, idx y = m
      · obtain ⟨y, hy⟩ := hm
        obtain ⟨Ky, hKy⟩ := hex y
        refine ⟨max K Ky, fun x hx => ?_⟩
        by_cases hlt : idx x < m
        · exact hrb_mono_le (hmono x) (Nat.le_max_left _ _) (hK x hlt)
        · have heq : idx x = m := by omega
          have hxy : x = y := hinj x y (heq.trans hy.symm)
          subst hxy
          exact hrb_mono_le (hmono x) (Nat.le_max_right _ _) hKy
      · refine ⟨K, fun x hx => ?_⟩
        by_cases hlt : idx x < m
        · exact hK x hlt
        · have heq : idx x = m := by omega
          exact absurd ⟨x, heq⟩ hm
  obtain ⟨K, hK⟩ := key N
  exact ⟨K, fun x => hK x (hb x)⟩

/-- Correctness over abstract views of the run (times are offsets from the start). -/
theorem hrb_correctness_core {node quorumA quorumB : Type}
    (memberA : node → quorumA → Bool) (memberB : node → quorumB → Bool)
    (faultA faultC faultS faultI rcvInit : node → Bool)
    (idx : node → Nat) (N : Nat)
    (h_bound : ∀ n, idx n < N) (h_inj : ∀ n m, idx n = idx m → n = m)
    (h_corrB : ∃ B, ∀ x, memberB x B = true →
        ¬faultC x = true ∧ ¬faultI x = true ∧ ¬faultS x = true ∧ ¬faultA x = true)
    (h_aob : ∀ A, ∃ x, memberA x A = true ∧ ¬faultS x = true ∧ ¬faultA x = true)
    (h_bsa : ∀ B, ∃ A, ∀ x, memberA x A = true →
        memberB x B = true ∧ ¬faultI x = true ∧ ¬faultA x = true)
    (SM RM : Nat → node → node → Prop) (AC : Nat → node → Prop)
    (hRM : ∀ k a c, ¬faultS c = true → ¬faultA c = true → RM k a c → RM (k + 1) a c)
    (hInitWF : ∀ k n, ¬faultC n = true → ¬faultI n = true → ¬faultS n = true →
        ¬faultA n = true → rcvInit n = true → ∃ j, ∀ d, SM (k + j) n d)
    (hMsgWF : ∀ k c s, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
        ¬faultA c = true → SM k s c → ∃ j, RM (k + j) s c)
    (hCorrB : ∀ k c, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
        ¬faultA c = true → (∃ b, ∀ src, memberB src b = true → RM k src c) → AC k c)
    (hRcv : ∀ n, ¬faultS n = true → ¬faultA n = true → rcvInit n = true) :
    ∃ k c, (¬faultC c = true ∧ ¬faultI c = true ∧ ¬faultS c = true ∧ ¬faultA c = true) ∧
      AC k c := by
  obtain ⟨B, hB⟩ := h_corrB
  obtain ⟨A, hA⟩ := h_bsa B
  obtain ⟨c, hcA, -, -⟩ := h_aob A
  have hcB := (hA c hcA).1
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hB c hcB
  have hex : ∀ src, ∃ k, (memberB src B = true → RM k src c) := by
    intro src
    by_cases hs : memberB src B = true
    · obtain ⟨s1, s2, s3, s4⟩ := hB src hs
      obtain ⟨j, hj⟩ := hInitWF 0 src s1 s2 s3 s4 (hRcv src s3 s4)
      obtain ⟨j', hj'⟩ := hMsgWF (0 + j) c src hc1 hc2 hc3 hc4 (hj c)
      exact ⟨0 + j + j', fun _ => hj'⟩
    · exact ⟨0, fun h => absurd h hs⟩
  obtain ⟨K, hK⟩ := hrb_common_bound idx N h_bound h_inj
    (fun src k => memberB src B = true → RM k src c)
    (fun src k h hm => hRM k src c hc3 hc4 (h hm)) hex
  exact ⟨K, c, ⟨hc1, hc2, hc3, hc4⟩, hCorrB K c hc1 hc2 hc3 hc4 ⟨B, fun src hs => hK src hs⟩⟩

/-- Relay over abstract views of the run (times are offsets from the start). -/
theorem hrb_relay_core {node quorumA quorumB : Type}
    (memberA : node → quorumA → Bool) (memberB : node → quorumB → Bool)
    (faultA faultC faultS faultI : node → Bool)
    (idx : node → Nat) (N : Nat)
    (h_bound : ∀ n, idx n < N) (h_inj : ∀ n m, idx n = idx m → n = m)
    (h_corrB : ∃ B, ∀ x, memberB x B = true →
        ¬faultC x = true ∧ ¬faultI x = true ∧ ¬faultS x = true ∧ ¬faultA x = true)
    (h_bsa : ∀ B, ∃ A, ∀ x, memberA x A = true →
        memberB x B = true ∧ ¬faultI x = true ∧ ¬faultA x = true)
    (SM RM : Nat → node → node → Prop) (AC : Nat → node → Prop)
    (hRM : ∀ k a c, ¬faultS c = true → ¬faultA c = true → RM k a c → RM (k + 1) a c)
    (hMsgWF : ∀ k c s, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
        ¬faultA c = true → SM k s c → ∃ j, RM (k + j) s c)
    (hSymRow : ∀ k n, ¬faultI n = true → ¬faultA n = true →
        (∀ d, SM k n d) ∨ (∀ d, ¬SM k n d))
    (hObRcv : ∀ k s d, ¬faultS d = true → ¬faultA d = true → RM k s d → SM k s d)
    (hObAcc : ∀ k n, ¬faultS n = true → ¬faultA n = true → AC k n →
        ∃ b, ∀ src, memberB src b = true → RM k src n)
    (hCorrA : ∀ k c, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
        ¬faultA c = true → (∃ a, ∀ src, memberA src a = true → RM k src c) → ∀ d, SM k c d)
    (hCorrB : ∀ k c, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
        ¬faultA c = true → (∃ b, ∀ src, memberB src b = true → RM k src c) → AC k c)
    (hAcc : ∃ k0 n0, (¬faultS n0 = true ∧ ¬faultA n0 = true) ∧ AC k0 n0) :
    ∃ k, ∀ c, (¬faultC c = true ∧ ¬faultI c = true ∧ ¬faultS c = true ∧ ¬faultA c = true) →
      AC k c := by
  obtain ⟨k0, n0, ⟨hn0S, hn0A⟩, hacc⟩ := hAcc
  obtain ⟨b, hb⟩ := hObAcc k0 n0 hn0S hn0A hacc
  obtain ⟨A, hA⟩ := h_bsa b
  have hAsent : ∀ src, memberA src A = true → ∀ d, SM k0 src d := by
    intro src hs
    obtain ⟨hsb, hsI, hsA⟩ := hA src hs
    have hsn := hObRcv k0 src n0 hn0S hn0A (hb src hsb)
    rcases hSymRow k0 src hsI hsA with h | h
    · exact h
    · exact absurd hsn (h n0)
  have hCorrSent : ∀ c, ¬faultC c = true → ¬faultI c = true → ¬faultS c = true →
      ¬faultA c = true → ∃ K, ∀ d, SM K c d := by
    intro c c1 c2 c3 c4
    have hex : ∀ src, ∃ k, (memberA src A = true → RM k src c) := by
      intro src
      by_cases hs : memberA src A = true
      · obtain ⟨j, hj⟩ := hMsgWF k0 c src c1 c2 c3 c4 (hAsent src hs c)
        exact ⟨k0 + j, fun _ => hj⟩
      · exact ⟨0, fun h => absurd h hs⟩
    obtain ⟨K, hK⟩ := hrb_common_bound idx N h_bound h_inj
      (fun src k => memberA src A = true → RM k src c)
      (fun src k h hm => hRM k src c c3 c4 (h hm)) hex
    exact ⟨K, hCorrA K c c1 c2 c3 c4 ⟨A, fun src hs => hK src hs⟩⟩
  obtain ⟨B, hB⟩ := h_corrB
  have hRcvB : ∀ c, ∃ k, ((¬faultC c = true ∧ ¬faultI c = true ∧ ¬faultS c = true ∧
      ¬faultA c = true) → ∀ src, memberB src B = true → RM k src c) := by
    intro c
    by_cases hc : (¬faultC c = true ∧ ¬faultI c = true ∧ ¬faultS c = true ∧ ¬faultA c = true)
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      have hex : ∀ src, ∃ k, (memberB src B = true → RM k src c) := by
        intro src
        by_cases hs : memberB src B = true
        · obtain ⟨s1, s2, s3, s4⟩ := hB src hs
          obtain ⟨Ks, hKs⟩ := hCorrSent src s1 s2 s3 s4
          obtain ⟨j, hj⟩ := hMsgWF Ks c src c1 c2 c3 c4 (hKs c)
          exact ⟨Ks + j, fun _ => hj⟩
        · exact ⟨0, fun h => absurd h hs⟩
      obtain ⟨K, hK⟩ := hrb_common_bound idx N h_bound h_inj
        (fun src k => memberB src B = true → RM k src c)
        (fun src k h hm => hRM k src c c3 c4 (h hm)) hex
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hc⟩
  obtain ⟨K, hK⟩ := hrb_common_bound idx N h_bound h_inj
    (fun c k => (¬faultC c = true ∧ ¬faultI c = true ∧ ¬faultS c = true ∧ ¬faultA c = true) →
      ∀ src, memberB src B = true → RM k src c)
    (fun c k h hc src hs => hRM k src c hc.2.2.1 hc.2.2.2 (h hc src hs)) hRcvB
  exact ⟨K, fun c hc => hCorrB K c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ⟨B, fun src hs => hK c hc src hs⟩⟩
end

-- lemma module HrbExists
section
theorem hrb_exists_ite {σ : Type} {c : Prop} {inst : Decidable c} {P Q : σ → Prop}
    (hP : ∃ s, P s) (hQ : ∃ s, Q s) : ∃ s, @ite Prop c inst (P s) (Q s) := by
  by_cases hc : c
  · obtain ⟨s, hs⟩ := hP
    exact ⟨s, by rw [if_pos hc]; exact hs⟩
  · obtain ⟨s, hs⟩ := hQ
    exact ⟨s, by rw [if_neg hc]; exact hs⟩

theorem hrb_exists_and_left {σ : Type} {A : Prop} {P : σ → Prop} (ha : A) (h : ∃ s, P s) :
    ∃ s, A ∧ P s := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, ha, hs⟩

theorem hrb_or_em_elim {P R : Prop} (Q : Prop) (h1 : P → R) (h2 : Q → R) (h3 : ¬P → Q) : R := by
  by_cases hp : P
  · exact h1 hp
  · exact h2 (h3 hp)
end

-- `Symmetric(n)` is inlined as `¬ faultI n ∧ ¬ faultA n`; `Obedient` and `Correct` are the
-- model's ghost relations of the same names. `HasAQuorumRcv(n, rcvMsg)` and
-- `HasBQuorumRcv(n, rcvMsg)` are inlined as the model's quorum tests.
invariant [SymRow]
  ∀ n : node, (¬ faultI n ∧ ¬ faultA n) → ((∀ d : node, sentMsg n d) ∨ (∀ d : node, ¬ sentMsg n d))

invariant [ObRcv]
  ∀ s d : node, Obedient d → rcvMsg s d → sentMsg s d

invariant [ObAcc]
  ∀ n : node, Obedient n → accept n → ∃ b : quorumB, ∀ src : node, memberB src b → rcvMsg src n

invariant [SafeInv]
  (∀ m : node, Obedient m → ¬ rcvInit m) → ∀ m d : node, Obedient m → ¬ sentMsg m d

invariant [CorrA]
  ∀ c : node, Correct c → (∃ a : quorumA, ∀ src : node, memberA src a → rcvMsg src c) →
    ∀ d : node, sentMsg c d

invariant [CorrB]
  ∀ c : node, Correct c → (∃ b : quorumB, ∀ src : node, memberB src b → rcvMsg src c) → accept c

-- The model's safety property, from the given clauses in one state: an obedient acceptor
-- has a B-quorum of receipts (ObAcc); that B-quorum contains an A-quorum, which has an
-- obedient member (assumptions); the receipt from it was sent (ObRcv), which SafeInv
-- forbids when no obedient node received the initial message.
derive [Unforgeability] from [ObAcc, ObRcv, SafeInv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Correctness]
  intro hFair hRcv
  obtain ⟨hF1, hF2⟩ := hFair
  simp only [Lentil.tl_forall] at hF1 hF2
  simp only [Assumptions, node_index_bounded, node_index_injective, correct_b_quorum,
    a_quorum_has_obedient_node, b_quorum_contains_symmetric_a_quorum] at hass
  obtain ⟨hA1, hA2, hA3, hA4, hA5, -⟩ := hass
  simp only [Lentil.state_pred, Obedient] at hRcv
  -- sentMsg only grows
  have hSM : ∀ k a b,
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + 1)) : State χ).sentMsg a b = true := by
    intro k a b h
    have step := hNext k
    clear hNext hInv hF1 hF2 hRcv hInit hA1 hA2 hA3 hA4 hA5
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    generalize e (i + k + 1) = post at step ⊢
    cases label
    case ReceiveMsgI n s =>
      simp only [nextSimp, substateSimp] at step
      obtain ⟨x, -, -, hx1, hx2, step⟩ := step
      have hx : ∀ D,
          (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n D = true →
          x D = true := by
        intro D hD
        exact hrb_or_em_elim _ (fun hq => hx1 hq D hD) (fun hq => (hx2 hq D).trans hD)
          (fun hq => by simpa using hq)
      split_ifs at step <;> subst step <;> simp only [IsSubStateOf.getFrom_setIn_idempotent] <;>
        erw [(χ_rep_lawful State.Label.sentMsg).get_setSingle (by infer_instance_for_iterated_prod)] <;>
        simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] <;>
        grind
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals (
      repeat' (first | (obtain ⟨_, step⟩ := step) | (split_ifs at step) | (subst step)))
    all_goals (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
    all_goals (try erw [(χ_rep_lawful State.Label.sentMsg).get_setSingle (by infer_instance_for_iterated_prod)])
    all_goals (try simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain])
    all_goals (first | exact h | (intro _; exact h) | grind)
  -- an obedient node's received messages only grow
  have hRM : ∀ k a c, ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a c = true →
      (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + 1)) : State χ).rcvMsg a c = true := by
    intro k a c hcS hcA h
    have step := hNext k
    clear hNext hInv hF1 hF2 hRcv hInit hA1 hA2 hA3 hA4 hA5 hSM
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    generalize e (i + k + 1) = post at step ⊢
    cases label <;> simp only [nextSimp, substateSimp] at step
    all_goals (
      repeat' (first | (obtain ⟨_, step⟩ := step) | (split_ifs at step) | (subst step)))
    all_goals (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
    all_goals (try erw [(χ_rep_lawful State.Label.rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)])
    all_goals (try simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain])
    all_goals (first | exact h | (intro _; exact h) | grind)
  -- weak fairness of ReceiveInit: a correct node with the initial message eventually sends to all
  have hInitWF : ∀ k n, ¬(readFrom th : Theory node quorumA quorumB).faultC n = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI n = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS n = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA n = true →
      (readFrom th : Theory node quorumA quorumB).rcvInit n = true →
      ∃ j, ∀ d, (χ_rep State.Label.sentMsg).get (getFrom (e (i + (k + j))) : State χ).sentMsg n d = true := by
    intro k n c1 c2 c3 c4 hr
    by_contra hcon
    have hcon' : ∀ j, ∃ d,
        ¬(χ_rep State.Label.sentMsg).get (getFrom (e (i + k + j)) : State χ).sentMsg n d = true := by
      intro j
      have hj := not_exists.mp hcon j
      rw [not_forall] at hj
      obtain ⟨d, hd⟩ := hj
      exact ⟨d, by rw [Nat.add_assoc]; exact hd⟩
    have f := hF1 n
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually,
      Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred,
      Lentil.enabled, Lentil.tl_and] at f
    obtain ⟨k1, -, hstep⟩ := f k (fun k1 => by
      obtain ⟨d, hd⟩ := hcon' k1
      refine hrb_exists_and_left ?_ ?_
      · simp only [NonstutteringInit, Correct]
        exact ⟨⟨c1, c2, c3, c4⟩, hr, d, hd⟩
      · simp only [nextSimp, substateSimp]
        exact hrb_exists_and_left hr ⟨_, rfl⟩)
    obtain ⟨d, hd⟩ := hcon' (k1 + 1)
    apply hd
    simp only [nextSimp, substateSimp] at hstep
    obtain ⟨-, hpost⟩ := hstep
    rw [show i + k + (k1 + 1) = i + k + k1 + 1 by omega, ← hpost]
    simp only [IsSubStateOf.getFrom_setIn_idempotent]
    erw [(χ_rep_lawful State.Label.sentMsg).get_setSingle (by infer_instance_for_iterated_prod)]
    simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
  -- weak fairness of ReceiveMsg: a message sent to a correct node is eventually received
  have hMsgWF : ∀ k c s, ¬(readFrom th : Theory node quorumA quorumB).faultC c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s c = true →
      ∃ j, (χ_rep State.Label.rcvMsg).get (getFrom (e (i + (k + j))) : State χ).rcvMsg s c = true := by
    intro k c s c1 c2 c3 c4 hs
    by_contra hcon
    have hcon' : ∀ j,
        ¬(χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + j)) : State χ).rcvMsg s c = true := by
      intro j hj
      exact hcon ⟨j, by rw [← Nat.add_assoc]; exact hj⟩
    have hs' : ∀ j,
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + j)) : State χ).sentMsg s c = true := by
      intro j
      induction j with
      | zero => exact hs
      | succ j ih =>
        have h1 := hSM (k + j) s c (by rw [← Nat.add_assoc]; exact ih)
        rw [← Nat.add_assoc] at h1
        exact h1
    have f := hF2 c s
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually,
      Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred,
      Lentil.enabled, Lentil.tl_and] at f
    obtain ⟨k1, -, hstep⟩ := f k (fun k1 => by
      refine hrb_exists_and_left ?_ ?_
      · simp only [NonstutteringMsg, Correct]
        exact ⟨⟨c1, c2, c3, c4⟩, hs' k1, Or.inl (hcon' k1)⟩
      · simp only [nextSimp, substateSimp]
        exact hrb_exists_and_left (hs' k1)
          (hrb_exists_ite (hrb_exists_ite ⟨_, rfl⟩ ⟨_, rfl⟩) (hrb_exists_ite ⟨_, rfl⟩ ⟨_, rfl⟩)))
    apply hcon' (k1 + 1)
    simp only [nextSimp, substateSimp] at hstep
    obtain ⟨-, hpost⟩ := hstep
    rw [show i + k + (k1 + 1) = i + k + k1 + 1 by omega]
    split_ifs at hpost <;> rw [← hpost] <;> simp only [IsSubStateOf.getFrom_setIn_idempotent] <;>
      erw [(χ_rep_lawful State.Label.rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)] <;>
      simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] <;>
      simp
  -- CorrB from the invariant
  have hCorrB : ∀ k c, ¬(readFrom th : Theory node quorumA quorumB).faultC c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (∃ b, ∀ src, (readFrom th : Theory node quorumA quorumB).memberB src b = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
      (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true := by
    intro k c c1 c2 c3 c4 hq
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, CorrB, Correct] at inv
    exact inv.2.2.2.2.2.2 c ⟨c1, c2, c3, c4⟩ hq
  obtain ⟨K, c, ⟨c1, c2, c3, c4⟩, hacc⟩ := hrb_correctness_core
    (readFrom th : Theory node quorumA quorumB).memberA
    (readFrom th : Theory node quorumA quorumB).memberB
    (readFrom th : Theory node quorumA quorumB).faultA
    (readFrom th : Theory node quorumA quorumB).faultC
    (readFrom th : Theory node quorumA quorumB).faultS
    (readFrom th : Theory node quorumA quorumB).faultI
    (readFrom th : Theory node quorumA quorumB).rcvInit
    (readFrom th : Theory node quorumA quorumB).nodeIndex
    (readFrom th : Theory node quorumA quorumB).nodeCount
    hA1 hA2 hA3 hA4 hA5
    (fun k a b => (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true)
    (fun k a b => (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a b = true)
    (fun k a => (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept a = true)
    hRM hInitWF hMsgWF hCorrB (fun n h1 h2 => hRcv n ⟨h1, h2⟩)
  simp only [Lentil.eventually, Lentil.state_pred]
  refine ⟨K, c, ?_, hacc⟩
  simp only [Correct]
  exact ⟨c1, c2, c3, c4⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Relay]
  intro hFair hEv
  obtain ⟨hF1, hF2⟩ := hFair
  simp only [Lentil.tl_forall] at hF1 hF2
  simp only [Assumptions, node_index_bounded, node_index_injective, correct_b_quorum,
    a_quorum_has_obedient_node, b_quorum_contains_symmetric_a_quorum] at hass
  obtain ⟨hA1, hA2, hA3, hA4, hA5, -⟩ := hass
  -- sentMsg only grows
  have hSM : ∀ k a b,
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + 1)) : State χ).sentMsg a b = true := by
    intro k a b h
    have step := hNext k
    clear hNext hInv hF1 hF2 hEv hInit hA1 hA2 hA3 hA4 hA5
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    generalize e (i + k + 1) = post at step ⊢
    cases label
    case ReceiveMsgI n s =>
      simp only [nextSimp, substateSimp] at step
      obtain ⟨x, -, -, hx1, hx2, step⟩ := step
      have hx : ∀ D,
          (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n D = true →
          x D = true := by
        intro D hD
        exact hrb_or_em_elim _ (fun hq => hx1 hq D hD) (fun hq => (hx2 hq D).trans hD)
          (fun hq => by simpa using hq)
      split_ifs at step <;> subst step <;> simp only [IsSubStateOf.getFrom_setIn_idempotent] <;>
        erw [(χ_rep_lawful State.Label.sentMsg).get_setSingle (by infer_instance_for_iterated_prod)] <;>
        simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] <;>
        grind
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals (
      repeat' (first | (obtain ⟨_, step⟩ := step) | (split_ifs at step) | (subst step)))
    all_goals (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
    all_goals (try erw [(χ_rep_lawful State.Label.sentMsg).get_setSingle (by infer_instance_for_iterated_prod)])
    all_goals (try simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain])
    all_goals (first | exact h | (intro _; exact h) | grind)
  -- an obedient node's received messages only grow
  have hRM : ∀ k a c, ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a c = true →
      (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + 1)) : State χ).rcvMsg a c = true := by
    intro k a c hcS hcA h
    have step := hNext k
    clear hNext hInv hF1 hF2 hEv hInit hA1 hA2 hA3 hA4 hA5 hSM
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    generalize e (i + k + 1) = post at step ⊢
    cases label <;> simp only [nextSimp, substateSimp] at step
    all_goals (
      repeat' (first | (obtain ⟨_, step⟩ := step) | (split_ifs at step) | (subst step)))
    all_goals (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
    all_goals (try erw [(χ_rep_lawful State.Label.rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)])
    all_goals (try simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain])
    all_goals (first | exact h | (intro _; exact h) | grind)
  -- weak fairness of ReceiveMsg: a message sent to a correct node is eventually received
  have hMsgWF : ∀ k c s, ¬(readFrom th : Theory node quorumA quorumB).faultC c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s c = true →
      ∃ j, (χ_rep State.Label.rcvMsg).get (getFrom (e (i + (k + j))) : State χ).rcvMsg s c = true := by
    intro k c s c1 c2 c3 c4 hs
    by_contra hcon
    have hcon' : ∀ j,
        ¬(χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + j)) : State χ).rcvMsg s c = true := by
      intro j hj
      exact hcon ⟨j, by rw [← Nat.add_assoc]; exact hj⟩
    have hs' : ∀ j,
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + j)) : State χ).sentMsg s c = true := by
      intro j
      induction j with
      | zero => exact hs
      | succ j ih =>
        have h1 := hSM (k + j) s c (by rw [← Nat.add_assoc]; exact ih)
        rw [← Nat.add_assoc] at h1
        exact h1
    have f := hF2 c s
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually,
      Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred,
      Lentil.enabled, Lentil.tl_and] at f
    obtain ⟨k1, -, hstep⟩ := f k (fun k1 => by
      refine hrb_exists_and_left ?_ ?_
      · simp only [NonstutteringMsg, Correct]
        exact ⟨⟨c1, c2, c3, c4⟩, hs' k1, Or.inl (hcon' k1)⟩
      · simp only [nextSimp, substateSimp]
        exact hrb_exists_and_left (hs' k1)
          (hrb_exists_ite (hrb_exists_ite ⟨_, rfl⟩ ⟨_, rfl⟩) (hrb_exists_ite ⟨_, rfl⟩ ⟨_, rfl⟩)))
    apply hcon' (k1 + 1)
    simp only [nextSimp, substateSimp] at hstep
    obtain ⟨-, hpost⟩ := hstep
    rw [show i + k + (k1 + 1) = i + k + k1 + 1 by omega]
    split_ifs at hpost <;> rw [← hpost] <;> simp only [IsSubStateOf.getFrom_setIn_idempotent] <;>
      erw [(χ_rep_lawful State.Label.rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)] <;>
      simp only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] <;>
      simp
  -- CorrB from the invariant
  have hCorrB : ∀ k c, ¬(readFrom th : Theory node quorumA quorumB).faultC c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (∃ b, ∀ src, (readFrom th : Theory node quorumA quorumB).memberB src b = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
      (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true := by
    intro k c c1 c2 c3 c4 hq
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, CorrB, Correct] at inv
    exact inv.2.2.2.2.2.2 c ⟨c1, c2, c3, c4⟩ hq
  -- SymRow, ObRcv, ObAcc and CorrA from the invariant
  have hSymRow : ∀ k n, ¬(readFrom th : Theory node quorumA quorumB).faultI n = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA n = true →
      (∀ d, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true) ∨
      (∀ d, ¬(χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true) := by
    intro k n h1 h2
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, SymRow] at inv
    exact inv.2.1 n ⟨h1, h2⟩
  have hObRcv : ∀ k s d, ¬(readFrom th : Theory node quorumA quorumB).faultS d = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA d = true →
      (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg s d = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s d = true := by
    intro k s d h1 h2 hr
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, ObRcv, Obedient] at inv
    exact inv.2.2.1 s d ⟨h1, h2⟩ hr
  have hObAcc : ∀ k n, ¬(readFrom th : Theory node quorumA quorumB).faultS n = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA n = true →
      (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept n = true →
      ∃ b, ∀ src, (readFrom th : Theory node quorumA quorumB).memberB src b = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src n = true := by
    intro k n h1 h2 ha
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, ObAcc, Obedient] at inv
    exact inv.2.2.2.1 n ⟨h1, h2⟩ ha
  have hCorrA : ∀ k c, ¬(readFrom th : Theory node quorumA quorumB).faultC c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultI c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultS c = true →
      ¬(readFrom th : Theory node quorumA quorumB).faultA c = true →
      (∃ a, ∀ src, (readFrom th : Theory node quorumA quorumB).memberA src a = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
      ∀ d, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg c d = true := by
    intro k c c1 c2 c3 c4 hq
    have inv := hInv k
    simp only [Lentil.state_pred, Invariants, CorrA, Correct] at inv
    exact inv.2.2.2.2.2.1 c ⟨c1, c2, c3, c4⟩ hq
  -- the premise: some obedient node eventually accepts
  have hAcc : ∃ k0 n0, (¬(readFrom th : Theory node quorumA quorumB).faultS n0 = true ∧
      ¬(readFrom th : Theory node quorumA quorumB).faultA n0 = true) ∧
      (χ_rep State.Label.accept).get (getFrom (e (i + k0)) : State χ).accept n0 = true := by
    simp only [Lentil.eventually, Lentil.state_pred, Obedient] at hEv
    obtain ⟨k0, n0, ⟨h1, h2⟩, ha⟩ := hEv
    exact ⟨k0, n0, ⟨h1, h2⟩, ha⟩
  obtain ⟨K, hK⟩ := hrb_relay_core
    (readFrom th : Theory node quorumA quorumB).memberA
    (readFrom th : Theory node quorumA quorumB).memberB
    (readFrom th : Theory node quorumA quorumB).faultA
    (readFrom th : Theory node quorumA quorumB).faultC
    (readFrom th : Theory node quorumA quorumB).faultS
    (readFrom th : Theory node quorumA quorumB).faultI
    (readFrom th : Theory node quorumA quorumB).nodeIndex
    (readFrom th : Theory node quorumA quorumB).nodeCount
    hA1 hA2 hA3 hA5
    (fun k a b => (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true)
    (fun k a b => (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a b = true)
    (fun k a => (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept a = true)
    hRM hMsgWF hSymRow hObRcv hObAcc hCorrA hCorrB hAcc
  simp only [Lentil.eventually, Lentil.state_pred]
  refine ⟨K, fun c hc => ?_⟩
  simp only [Correct] at hc
  exact hK c hc

end IvyReliableBroadcast
