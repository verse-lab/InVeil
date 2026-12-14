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

-- lemma module RBCore
section
theorem rb_all_eventually {N : Type} (idx : N → Nat) (cnt : Nat)
    (hidx : ∀ n, idx n < cnt) (hinj : ∀ n m, idx n = idx m → n = m)
    (P : N → Nat → Prop) (mono : ∀ n k, P n k → P n (k + 1)) (ev : ∀ n, ∃ k, P n k) :
    ∃ K, ∀ n, P n K := by
  have monoAdd : ∀ n k d, P n k → P n (k + d) := by
    intro n k d hk
    induction d with
    | zero => exact hk
    | succ d ih => exact mono n _ ih
  have monoLe : ∀ n k k', k ≤ k' → P n k → P n k' := by
    intro n k k' hle hk
    have h := monoAdd n k (k' - k) hk
    rwa [Nat.add_sub_cancel' hle] at h
  have key : ∀ m, ∃ K, ∀ n, idx n < m → P n K := by
    intro m
    induction m with
    | zero => exact ⟨0, fun n h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases hm : ∃ n0, idx n0 = m
      · obtain ⟨n0, hn0⟩ := hm
        obtain ⟨k0, hk0⟩ := ev n0
        refine ⟨max K k0, fun n hn => ?_⟩
        by_cases h : idx n < m
        · exact monoLe n K _ (Nat.le_max_left _ _) (hK n h)
        · have hEq : idx n = m := by omega
          have : n = n0 := hinj n n0 (hEq.trans hn0.symm)
          subst this
          exact monoLe n k0 _ (Nat.le_max_right _ _) hk0
      · refine ⟨K, fun n hn => ?_⟩
        by_cases h : idx n < m
        · exact hK n h
        · have hEq : idx n = m := by omega
          exact absurd ⟨n, hEq⟩ hm
  obtain ⟨K, hK⟩ := key cnt
  exact ⟨K, fun n => hK n (hidx n)⟩

theorem rb_correctness_core {N QA QB : Type}
    (memberA : N → QA → Bool) (memberB : N → QB → Bool)
    (fA fC fS fI rI : N → Bool) (idx : N → Nat) (cnt : Nat)
    (hidx : ∀ n, idx n < cnt) (hinj : ∀ n m, idx n = idx m → n = m)
    (hB : ∃ B, ∀ n, memberB n B = true → ¬fC n = true ∧ ¬fI n = true ∧ ¬fS n = true ∧ ¬fA n = true)
    (hAob : ∀ A, ∃ n, memberA n A = true ∧ ¬fS n = true ∧ ¬fA n = true)
    (hBA : ∀ B, ∃ A, ∀ n, memberA n A = true → memberB n B = true ∧ ¬fI n = true ∧ ¬fA n = true)
    (acc : Nat → N → Bool) (snt rcv : Nat → N → N → Bool)
    (rcvMono : ∀ k a c, ¬fS c = true → ¬fA c = true → rcv k a c = true → rcv (k + 1) a c = true)
    (P1 : ∀ n, (¬fC n = true ∧ ¬fI n = true ∧ ¬fS n = true ∧ ¬fA n = true) → rI n = true →
      ∃ k, ∀ d, snt k n d = true)
    (P2 : ∀ c s k, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      ¬fI s = true → ¬fA s = true → snt k s c = true → ∃ k', rcv k' s c = true)
    (corrB : ∀ k c, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      (∃ b, ∀ src, memberB src b = true → rcv k src c = true) → acc k c = true)
    (hob : ∀ n, ¬fS n = true → ¬fA n = true → rI n = true) :
    ∃ k n, (¬fC n = true ∧ ¬fI n = true ∧ ¬fS n = true ∧ ¬fA n = true) ∧ acc k n = true := by
  obtain ⟨B, hBc⟩ := hB
  obtain ⟨A, hA⟩ := hBA B
  obtain ⟨c, hcA, -, -⟩ := hAob A
  have hcB : memberB c B = true := (hA c hcA).1
  have hc := hBc c hcB
  have ev : ∀ src, ∃ k, (memberB src B = true → rcv k src c = true) := by
    intro src
    by_cases hs : memberB src B = true
    · have hsc := hBc src hs
      obtain ⟨k1, hk1⟩ := P1 src hsc (hob src hsc.2.2.1 hsc.2.2.2)
      obtain ⟨k2, hk2⟩ := P2 c src k1 hc hsc.2.1 hsc.2.2.2 (hk1 c)
      exact ⟨k2, fun _ => hk2⟩
    · exact ⟨0, fun h => absurd h hs⟩
  obtain ⟨K, hK⟩ := rb_all_eventually idx cnt hidx hinj
    (fun src k => memberB src B = true → rcv k src c = true)
    (fun src k h hm => rcvMono k src c hc.2.2.1 hc.2.2.2 (h hm)) ev
  exact ⟨K, c, hc, corrB K c hc ⟨B, hK⟩⟩

theorem rb_relay_core {N QA QB : Type}
    (memberA : N → QA → Bool) (memberB : N → QB → Bool)
    (fA fC fS fI : N → Bool) (idx : N → Nat) (cnt : Nat)
    (hidx : ∀ n, idx n < cnt) (hinj : ∀ n m, idx n = idx m → n = m)
    (hB : ∃ B, ∀ n, memberB n B = true → ¬fC n = true ∧ ¬fI n = true ∧ ¬fS n = true ∧ ¬fA n = true)
    (hBA : ∀ B, ∃ A, ∀ n, memberA n A = true → memberB n B = true ∧ ¬fI n = true ∧ ¬fA n = true)
    (acc : Nat → N → Bool) (snt rcv : Nat → N → N → Bool)
    (rcvMono : ∀ k a c, ¬fS c = true → ¬fA c = true → rcv k a c = true → rcv (k + 1) a c = true)
    (accMono : ∀ k c, ¬fS c = true → ¬fA c = true → acc k c = true → acc (k + 1) c = true)
    (P2 : ∀ c s k, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      ¬fI s = true → ¬fA s = true → snt k s c = true → ∃ k', rcv k' s c = true)
    (symRow : ∀ k n, ¬fI n = true → ¬fA n = true →
      (∀ d, snt k n d = true) ∨ (∀ d, ¬snt k n d = true))
    (obRcv : ∀ k s d, ¬fS d = true → ¬fA d = true → rcv k s d = true → snt k s d = true)
    (obAcc : ∀ k n, ¬fS n = true → ¬fA n = true → acc k n = true →
      ∃ b, ∀ src, memberB src b = true → rcv k src n = true)
    (corrA : ∀ k c, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      (∃ a, ∀ src, memberA src a = true → rcv k src c = true) → ∀ d, snt k c d = true)
    (corrB : ∀ k c, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      (∃ b, ∀ src, memberB src b = true → rcv k src c = true) → acc k c = true)
    (h0 : ∃ k n, (¬fS n = true ∧ ¬fA n = true) ∧ acc k n = true) :
    ∃ k, ∀ n, (¬fC n = true ∧ ¬fI n = true ∧ ¬fS n = true ∧ ¬fA n = true) → acc k n = true := by
  obtain ⟨k0, n0, ⟨hn0S, hn0A⟩, hacc0⟩ := h0
  obtain ⟨b, hb⟩ := obAcc k0 n0 hn0S hn0A hacc0
  obtain ⟨A, hA⟩ := hBA b
  have hAsent : ∀ src, memberA src A = true → ∀ d, snt k0 src d = true := by
    intro src hsrc
    obtain ⟨hsb, hsI, hsA⟩ := hA src hsrc
    have hs : snt k0 src n0 = true := obRcv k0 src n0 hn0S hn0A (hb src hsb)
    rcases symRow k0 src hsI hsA with h | h
    · exact h
    · exact absurd hs (h n0)
  have stepA : ∀ c, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      ∃ k, ∀ d, snt k c d = true := by
    intro c hc
    have ev : ∀ src, ∃ k, (memberA src A = true → rcv k src c = true) := by
      intro src
      by_cases hs : memberA src A = true
      · obtain ⟨-, hsI, hsA⟩ := hA src hs
        obtain ⟨k', hk'⟩ := P2 c src k0 hc hsI hsA (hAsent src hs c)
        exact ⟨k', fun _ => hk'⟩
      · exact ⟨0, fun h => absurd h hs⟩
    obtain ⟨K, hK⟩ := rb_all_eventually idx cnt hidx hinj
      (fun src k => memberA src A = true → rcv k src c = true)
      (fun src k h hm => rcvMono k src c hc.2.2.1 hc.2.2.2 (h hm)) ev
    exact ⟨K, corrA K c hc ⟨A, hK⟩⟩
  obtain ⟨B, hBc⟩ := hB
  have stepB : ∀ c, (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      ∃ k, acc k c = true := by
    intro c hc
    have ev : ∀ src, ∃ k, (memberB src B = true → rcv k src c = true) := by
      intro src
      by_cases hs : memberB src B = true
      · have hsc := hBc src hs
        obtain ⟨k1, hk1⟩ := stepA src hsc
        obtain ⟨k2, hk2⟩ := P2 c src k1 hc hsc.2.1 hsc.2.2.2 (hk1 c)
        exact ⟨k2, fun _ => hk2⟩
      · exact ⟨0, fun h => absurd h hs⟩
    obtain ⟨K, hK⟩ := rb_all_eventually idx cnt hidx hinj
      (fun src k => memberB src B = true → rcv k src c = true)
      (fun src k h hm => rcvMono k src c hc.2.2.1 hc.2.2.2 (h hm)) ev
    exact ⟨K, corrB K c hc ⟨B, hK⟩⟩
  have ev : ∀ c, ∃ k, ((¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) →
      acc k c = true) := by
    intro c
    by_cases hc : (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true)
    · obtain ⟨k, hk⟩ := stepB c hc
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hc⟩
  exact rb_all_eventually idx cnt hidx hinj
    (fun c k => (¬fC c = true ∧ ¬fI c = true ∧ ¬fS c = true ∧ ¬fA c = true) → acc k c = true)
    (fun c k h hc => accMono k c hc.2.2.1 hc.2.2.2 (h hc)) ev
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

-- The model's safety target, derived in one state: an obedient acceptor N has a B-quorum of
-- receipts (ObAcc); that B-quorum contains a symmetric A-quorum with an obedient member M
-- (model assumptions); M's message to N was sent (ObRcv); so SafeInv's premise fails.
derive [Unforgeability] from [ObRcv, ObAcc, SafeInv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Correctness]
  intro hFair hOb
  simp only [Lentil.tl_and, Lentil.tl_forall, Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.enabled] at hFair hOb ⊢
  obtain ⟨hFI, hFM⟩ := hFair
  simp only [Assumptions, invSimp] at hass
  obtain ⟨hIdx, hInj, hBq, hAob, hBA, -⟩ := hass
  have STEP : ∀ k : ℕ,
      (∀ a b : node, ¬ (readFrom th : Theory node quorumA quorumB).faultI a = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA a = true →
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true →
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + 1)) : State χ).sentMsg a b = true) ∧
      (∀ a c : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a c = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + 1)) : State χ).rcvMsg a c = true) ∧
      (∀ c : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true →
        (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true →
        (χ_rep State.Label.accept).get (getFrom (e (i + k + 1)) : State χ).accept c = true) := by
    intro k
    have hk := hNext k
    simp only [Lentil.action_pred, NextStep, NextTr] at hk
    obtain ⟨lbl, hk⟩ := hk
    clear hFI hFM hOb hInv hInit hNext
    cases lbl with
    | ReceiveInit n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hg, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | ReceiveMsg n s =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hg, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | ReceiveMsgC n s send =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hc, hg, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | ReceiveInitI n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hI, hr, hx, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | ReceiveMsgI n s =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hI, hg, hx1, hx2, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | FaultySendS n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hS, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | FaultyStateSA n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hSA, x1, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | FaultySendA n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hA, hx, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | stutter =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      rw [← hk]
      exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h⟩
  have INV : ∀ k : ℕ,
      (∀ n : node, ¬ (readFrom th : Theory node quorumA quorumB).faultI n = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA n = true →
        (∀ d : node, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true) ∨ (∀ d : node, ¬ (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true)) ∧
      (∀ s d : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS d = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA d = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg s d = true → (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s d = true) ∧
      (∀ n : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS n = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA n = true → (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept n = true →
        ∃ b : quorumB, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberB src b = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src n = true) ∧
      (∀ c : node, (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
        (∃ a : quorumA, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberA src a = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
        ∀ d : node, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg c d = true) ∧
      (∀ c : node, (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
        (∃ b : quorumB, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberB src b = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
        (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true) := by
    intro k
    have h := hInv k
    simp only [Lentil.state_pred, Invariants, invSimp, ghostRelSimp, substateSimp] at h
    obtain ⟨-, hSym, hObR, hObA, -, hCA, hCB⟩ := h
    exact ⟨fun n h1 h2 => hSym n ⟨h1, h2⟩, fun s d h1 h2 => hObR s d ⟨h1, h2⟩,
      fun n h1 h2 => hObA n ⟨h1, h2⟩, hCA, hCB⟩
  have P1 : ∀ n : node, (¬ (readFrom th : Theory node quorumA quorumB).faultC n = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI n = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS n = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA n = true) → (readFrom th : Theory node quorumA quorumB).rcvInit n = true →
      ∃ k : ℕ, ∀ dst : node, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n dst = true := by
    intro n hc hr
    by_contra hcon
    have hnot : ∀ d : ℕ, ∃ dst : node, ¬ (χ_rep State.Label.sentMsg).get (getFrom (e (i + 0 + d)) : State χ).sentMsg n dst = true := by
      intro d
      by_contra h2
      apply hcon
      refine ⟨0 + d, fun dst => ?_⟩
      rw [← Nat.add_assoc]
      by_contra h3
      exact h2 ⟨dst, h3⟩
    obtain ⟨d, -, htr⟩ := hFI n 0 (fun d => by
      obtain ⟨dst, hdst⟩ := hnot d
      exact ⟨_, by simp only [ghostRelSimp, substateSimp]; exact ⟨hc, hr, dst, hdst⟩, by exact ⟨hr, rfl⟩⟩)
    apply hcon
    refine ⟨0 + d + 1, fun dst => ?_⟩
    simp only [nextSimp, substateSimp] at htr
    obtain ⟨-, hpost⟩ := htr
    rw [show i + (0 + d + 1) = i + 0 + d + 1 by omega, ← hpost]
    simp only [IsSubStateOf.getFrom_setIn_idempotent]
    open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
    open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
  have P2 : ∀ (c s : node) (k : ℕ), (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
      ¬ (readFrom th : Theory node quorumA quorumB).faultI s = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA s = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s c = true →
      ∃ k' : ℕ, (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k')) : State χ).rcvMsg s c = true := by
    intro c s k hc hsI hsA hsnt
    by_contra hcon
    have hpers : ∀ d : ℕ, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + d)) : State χ).sentMsg s c = true := by
      intro d
      induction d with
      | zero => exact hsnt
      | succ d ih =>
        have h := (STEP (k + d)).1 s c hsI hsA (by rw [← Nat.add_assoc]; exact ih)
        rw [← Nat.add_assoc] at h
        exact h
    have hnr : ∀ d : ℕ, ¬ (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + d)) : State χ).rcvMsg s c = true := by
      intro d h
      apply hcon
      exact ⟨k + d, by rw [← Nat.add_assoc]; exact h⟩
    obtain ⟨d, -, htr⟩ := hFM c s k (fun d => by
      simp only [ghostRelSimp, substateSimp, nextSimp]
      split_ifs <;> exact ⟨_, ⟨hc, hpers d, Or.inl (hnr d)⟩, hpers d, rfl⟩)
    apply hcon
    refine ⟨k + d + 1, ?_⟩
    simp only [nextSimp, substateSimp] at htr
    obtain ⟨-, htr⟩ := htr
    rw [show i + (k + d + 1) = i + k + d + 1 by omega]
    split_ifs at htr
    all_goals
      rw [← htr]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
  simp only [ghostRelSimp, substateSimp] at hOb ⊢
  obtain ⟨k, n, hn, hacc⟩ := rb_correctness_core (readFrom th : Theory node quorumA quorumB).memberA (readFrom th : Theory node quorumA quorumB).memberB (readFrom th : Theory node quorumA quorumB).faultA (readFrom th : Theory node quorumA quorumB).faultC (readFrom th : Theory node quorumA quorumB).faultS (readFrom th : Theory node quorumA quorumB).faultI (readFrom th : Theory node quorumA quorumB).rcvInit (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hIdx hInj hBq hAob hBA
    (fun k => ((χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept : node → Bool)) (fun k => ((χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg : node → node → Bool)) (fun k => ((χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg : node → node → Bool))
    (fun k a c h1 h2 h => (STEP k).2.1 a c h1 h2 h)
    (fun n hc hr => P1 n hc hr)
    (fun c s k hc h1 h2 h => P2 c s k hc h1 h2 h)
    (fun k c hc hb => (INV k).2.2.2.2 c hc hb)
    (fun n h1 h2 => hOb n ⟨h1, h2⟩)
  exact ⟨k, n, hn, hacc⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Relay]
  intro hFair hOb
  simp only [Lentil.tl_and, Lentil.tl_forall, Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.enabled] at hFair hOb ⊢
  obtain ⟨hFI, hFM⟩ := hFair
  simp only [Assumptions, invSimp] at hass
  obtain ⟨hIdx, hInj, hBq, hAob, hBA, -⟩ := hass
  have STEP : ∀ k : ℕ,
      (∀ a b : node, ¬ (readFrom th : Theory node quorumA quorumB).faultI a = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA a = true →
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg a b = true →
        (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + 1)) : State χ).sentMsg a b = true) ∧
      (∀ a c : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg a c = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + 1)) : State χ).rcvMsg a c = true) ∧
      (∀ c : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true →
        (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true →
        (χ_rep State.Label.accept).get (getFrom (e (i + k + 1)) : State χ).accept c = true) := by
    intro k
    have hk := hNext k
    simp only [Lentil.action_pred, NextStep, NextTr] at hk
    obtain ⟨lbl, hk⟩ := hk
    clear hFI hFM hOb hInv hInit hNext
    cases lbl with
    | ReceiveInit n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hg, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | ReceiveMsg n s =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hg, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | ReceiveMsgC n s send =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hc, hg, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | ReceiveInitI n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hI, hr, hx, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | ReceiveMsgI n s =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hI, hg, hx1, hx2, hk⟩ := hk
      split_ifs at hk
      all_goals
        rw [← hk]
        simp only [IsSubStateOf.getFrom_setIn_idempotent]
        open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
        open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
        grind
    | FaultySendS n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨hS, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | FaultyStateSA n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hSA, x1, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | FaultySendA n =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      obtain ⟨x, hA, hx, hpost⟩ := hk
      rw [← hpost]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
      grind
    | stutter =>
      dsimp only at hk
      simp only [nextSimp, substateSimp] at hk
      rw [← hk]
      exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h⟩
  have INV : ∀ k : ℕ,
      (∀ n : node, ¬ (readFrom th : Theory node quorumA quorumB).faultI n = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA n = true →
        (∀ d : node, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true) ∨ (∀ d : node, ¬ (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg n d = true)) ∧
      (∀ s d : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS d = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA d = true →
        (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg s d = true → (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s d = true) ∧
      (∀ n : node, ¬ (readFrom th : Theory node quorumA quorumB).faultS n = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA n = true → (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept n = true →
        ∃ b : quorumB, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberB src b = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src n = true) ∧
      (∀ c : node, (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
        (∃ a : quorumA, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberA src a = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
        ∀ d : node, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg c d = true) ∧
      (∀ c : node, (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
        (∃ b : quorumB, ∀ src : node, (readFrom th : Theory node quorumA quorumB).memberB src b = true → (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg src c = true) →
        (χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept c = true) := by
    intro k
    have h := hInv k
    simp only [Lentil.state_pred, Invariants, invSimp, ghostRelSimp, substateSimp] at h
    obtain ⟨-, hSym, hObR, hObA, -, hCA, hCB⟩ := h
    exact ⟨fun n h1 h2 => hSym n ⟨h1, h2⟩, fun s d h1 h2 => hObR s d ⟨h1, h2⟩,
      fun n h1 h2 => hObA n ⟨h1, h2⟩, hCA, hCB⟩
  have P2 : ∀ (c s : node) (k : ℕ), (¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧ ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true) →
      ¬ (readFrom th : Theory node quorumA quorumB).faultI s = true → ¬ (readFrom th : Theory node quorumA quorumB).faultA s = true →
      (χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg s c = true →
      ∃ k' : ℕ, (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k')) : State χ).rcvMsg s c = true := by
    intro c s k hc hsI hsA hsnt
    by_contra hcon
    have hpers : ∀ d : ℕ, (χ_rep State.Label.sentMsg).get (getFrom (e (i + k + d)) : State χ).sentMsg s c = true := by
      intro d
      induction d with
      | zero => exact hsnt
      | succ d ih =>
        have h := (STEP (k + d)).1 s c hsI hsA (by rw [← Nat.add_assoc]; exact ih)
        rw [← Nat.add_assoc] at h
        exact h
    have hnr : ∀ d : ℕ, ¬ (χ_rep State.Label.rcvMsg).get (getFrom (e (i + k + d)) : State χ).rcvMsg s c = true := by
      intro d h
      apply hcon
      exact ⟨k + d, by rw [← Nat.add_assoc]; exact h⟩
    obtain ⟨d, -, htr⟩ := hFM c s k (fun d => by
      simp only [ghostRelSimp, substateSimp, nextSimp]
      split_ifs <;> exact ⟨_, ⟨hc, hpers d, Or.inl (hnr d)⟩, hpers d, rfl⟩)
    apply hcon
    refine ⟨k + d + 1, ?_⟩
    simp only [nextSimp, substateSimp] at htr
    obtain ⟨-, htr⟩ := htr
    rw [show i + (k + d + 1) = i + k + d + 1 by omega]
    split_ifs at htr
    all_goals
      rw [← htr]
      simp only [IsSubStateOf.getFrom_setIn_idempotent]
      open Classical in veil_simp +instances only [(χ_rep_lawful .accept).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .sentMsg).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful .rcvMsg).get_setSingle (by infer_instance_for_iterated_prod)]
      open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
  simp only [ghostRelSimp, substateSimp] at hOb ⊢
  obtain ⟨k0, n0, hn0, hacc0⟩ := hOb
  obtain ⟨k, hk⟩ := rb_relay_core (readFrom th : Theory node quorumA quorumB).memberA (readFrom th : Theory node quorumA quorumB).memberB (readFrom th : Theory node quorumA quorumB).faultA (readFrom th : Theory node quorumA quorumB).faultC (readFrom th : Theory node quorumA quorumB).faultS (readFrom th : Theory node quorumA quorumB).faultI (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hIdx hInj hBq hBA
    (fun k => ((χ_rep State.Label.accept).get (getFrom (e (i + k)) : State χ).accept : node → Bool)) (fun k => ((χ_rep State.Label.sentMsg).get (getFrom (e (i + k)) : State χ).sentMsg : node → node → Bool)) (fun k => ((χ_rep State.Label.rcvMsg).get (getFrom (e (i + k)) : State χ).rcvMsg : node → node → Bool))
    (fun k a c h1 h2 h => (STEP k).2.1 a c h1 h2 h)
    (fun k c h1 h2 h => (STEP k).2.2 c h1 h2 h)
    (fun c s k hc h1 h2 h => P2 c s k hc h1 h2 h)
    (fun k n h1 h2 => (INV k).1 n h1 h2)
    (fun k s d h1 h2 h => (INV k).2.1 s d h1 h2 h)
    (fun k n h1 h2 h => (INV k).2.2.1 n h1 h2 h)
    (fun k c hc ha => (INV k).2.2.2.1 c hc ha)
    (fun k c hc hb => (INV k).2.2.2.2 c hc hb)
    ⟨k0, n0, hn0, hacc0⟩
  exact ⟨k, hk⟩

end IvyReliableBroadcast
