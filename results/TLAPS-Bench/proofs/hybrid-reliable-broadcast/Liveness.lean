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

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Correctness]
  set_option veil.temporal.moduleAtoms true in
    trintro ⟨hFairInit, hFairMsg⟩ hObInit
    have hA := hass
    obtain ⟨hb, hinj, ⟨B0, hB0⟩, hAob, hBA, _⟩ := hA
    have hb' : ∀ n : node, (readFrom th).nodeIndex n < (readFrom th).nodeCount := hb
    have hinj' : ∀ n m : node, (readFrom th).nodeIndex n = (readFrom th).nodeIndex m → n = m := hinj
    have hB0' : ∀ N : node, (readFrom th).memberB N B0 = true → ¬ (readFrom th).faultC N = true ∧ ¬ (readFrom th).faultI N = true ∧ ¬ (readFrom th).faultS N = true ∧ ¬ (readFrom th).faultA N = true := hB0
    have hAob' : ∀ A : quorumA, ∃ N, (readFrom th).memberA N A = true ∧ ¬ (readFrom th).faultS N = true ∧ ¬ (readFrom th).faultA N = true := hAob
    have hBA' : ∀ B : quorumB, ∃ A : quorumA, ∀ N : node, (readFrom th).memberA N A = true → (readFrom th).memberB N B = true ∧ ¬ (readFrom th).faultI N = true ∧ ¬ (readFrom th).faultA N = true := hBA
    obtain ⟨A0, hA0⟩ := hBA' B0
    obtain ⟨N0, hN0A, hN0S, hN0A'⟩ := hAob' A0
    have hN0B : (readFrom th).memberB N0 B0 = true := (hA0 N0 hN0A).1
    have hN0c := hB0' N0 hN0B
    thave hRIp : ⌞ ∀ n : node, ¬ (readFrom th).faultS n = true → ¬ (readFrom th).faultA n = true → (readFrom th).rcvInit n = true ⌟ by
      tclear * - hObInit
      unveil_temporal
      grind
    tpull_pure hRIp
    tclear hInit hObInit
    thave hSentMono : □ (∀ x y : node, ⌜ sentMsg x y ⌝ → ◯ ⌜ sentMsg x y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      rcases hNext with h' | h' | h' | h' | ⟨n, src, row, hfi, hsent, h1, h2, h3⟩ | h' | h' | h' | h'
      case inr.inr.inr.inr.inl =>
        by_cases hc : ∃ A, ∀ SRC, th.memberA SRC A = true → SRC = src ∨ s.rcvMsg SRC n = true
        · have h1' := h1 hc
          split_ifs at h3 <;> grind
        · push Not at hc
          have h2' := h2 hc
          split_ifs at h3 <;> grind
      all_goals (casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind)
    thave hRcvMono : □ (∀ x y : node, ⌜ ¬ faultS y ∧ ¬ faultA y ∧ rcvMsg x y ⌝ → ◯ ⌜ rcvMsg x y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind
    thave hAccMono : □ (∀ y : node, ⌜ ¬ faultS y ∧ ¬ faultA y ∧ accept y ⌝ → ◯ ⌜ accept y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind
    thave hInitSend : ∀ x : node, ⌜ Correct x ∧ rcvInit x ⌝ ↝ ⌜ ∀ D : node, sentMsg x D ⌝ by
      tintro x
      tobtain hF := hFairInit x
      tclear * - hNext hF
      thave hSplit : ⌜ Correct x ∧ rcvInit x ⌝ ⇒ (⌜ Correct x ∧ rcvInit x ∧ ∃ D : node, ¬ sentMsg x D ⌝ ∨ ⌜ ∀ D : node, sentMsg x D ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tmonotone
          unveil_temporal
          clear hass
          grind
        · tmonotone
          unveil_temporal
          all_goals grind
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hRecv : ∀ m src : node, ⌜ Correct m ∧ sentMsg src m ⌝ ↝ ⌜ rcvMsg src m ⌝ by
      tintro m src
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono
      thave hSplit : ⌜ Correct m ∧ sentMsg src m ⌝ ⇒ (⌜ Correct m ∧ sentMsg src m ∧ ¬ rcvMsg src m ⌝ ∨ ⌜ rcvMsg src m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          clear hass
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          all_goals grind
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hAcc : ∀ (m src : node) (B : quorumB), ⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ⌝ ↝ ⌜ accept m ⌝ by
      tintro m src B
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono hAccMono
      thave hSplit : ⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ⌝ ⇒ (⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ∧ ¬ accept m ⌝ ∨ ⌜ accept m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono hAccMono
          tmonotone
          unveil_temporal
          clear hass
          have hq : ∃ B', ∀ SRC, th.memberB SRC B' = true → SRC = src ∨ (¬src = SRC → s.rcvMsg SRC m = true) :=
            ⟨B, fun SRC hm => Or.inr (fun _ => h.2.2.2.1 SRC hm)⟩
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono hAccMono
          tmonotone
          unveil_temporal
          all_goals first
            | grind
            | (refine Or.inr (Or.inl ⟨?_, B, ?_⟩) <;> grind)
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hSend : ∀ (m src : node) (A : quorumA), ⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ⌝ ↝ ⌜ ∀ D : node, sentMsg m D ⌝ by
      tintro m src A
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono
      thave hSplit : ⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ⌝ ⇒ (⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ∧ ∃ D : node, ¬ sentMsg m D ⌝ ∨ ⌜ ∀ D : node, sentMsg m D ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          clear hass
          have hq : ∃ A', ∀ SRC, th.memberA SRC A' = true → SRC = src ∨ (¬src = SRC → s.rcvMsg SRC m = true) :=
            ⟨A, fun SRC hm => Or.inr (fun _ => h.2.2.2.1 SRC hm)⟩
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          all_goals first
            | grind
            | (refine Or.inr (Or.inr ⟨?_, A, ?_⟩) <;> grind)
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hC1 : ∀ x : node, ◇ □ ⌜ memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
      tintro x
      by_cases hx : (readFrom th).memberB x B0 = true
      · have hxc := hB0' x hx
        have hri := hRIp x hxc.2.2.1 hxc.2.2.2
        thave hNow : ⌜ Correct x ∧ rcvInit x ⌝ by
          tclear * -
          unveil_temporal
          all_goals grind
        thave hEv := Lentil.now_weaken_to_eventually hNow
        tobtain hLT := hInitSend x
        thave hStab : □ (⌜ ∀ D : node, sentMsg x D ⌝ → ◯ ⌜ ∀ D : node, sentMsg x D ⌝) by
          tclear * - hSentMono
          tmonotone
          unveil_temporal
          grind
        thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
        tclear * - hEA
        tmonotone
        unveil_temporal
        grind
      · tapply ea_of_always
        tclear * -
        tmonotone
        unveil_temporal
        grind
    thave hC2 : ◇ □ ⌜ ∀ x : node, memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
      thave h2 : ◇ □ ∀ x : node, ⌜ memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
        tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
        tassumption
      tclear * - h2
      tmonotone
      unveil_temporal
      grind
    thave hRB : ∀ src : node, ◇ □ ⌜ memberB src B0 → rcvMsg src N0 ⌝ by
      tintro src
      by_cases hs : (readFrom th).memberB src B0 = true
      · thave hEv : ◇ ⌜ Correct N0 ∧ sentMsg src N0 ⌝ by
          tclear * - hC2
          tapply ev_of_ea
          tmonotone
          unveil_temporal
          all_goals grind
        tobtain hLT := hRecv N0 src
        thave hStab : □ (⌜ rcvMsg src N0 ⌝ → ◯ ⌜ rcvMsg src N0 ⌝) by
          tclear * - hRcvMono
          tmonotone
          unveil_temporal
          grind
        thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
        tclear * - hEA
        tmonotone
        unveil_temporal
        grind
      · tapply ea_of_always
        tclear * -
        tmonotone
        unveil_temporal
        grind
    thave hRB2 : ◇ □ ⌜ ∀ src : node, memberB src B0 → rcvMsg src N0 ⌝ by
      thave h2 : ◇ □ ∀ src : node, ⌜ memberB src B0 → rcvMsg src N0 ⌝ by
        tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
        tassumption
      tclear * - h2
      tmonotone
      unveil_temporal
      grind
    thave hBoth := ea_and _ _ ⟨hRB2, hC2⟩
    thave hEv : ◇ ⌜ Correct N0 ∧ memberB N0 B0 ∧ sentMsg N0 N0 ∧ (∀ SRC : node, memberB SRC B0 → rcvMsg SRC N0) ⌝ by
      tclear * - hBoth
      tapply ev_of_ea
      tmonotone
      unveil_temporal
      all_goals grind
    tobtain hLT := hAcc N0 N0 B0
    thave hFin := ev_of_leads_to _ _ ⟨hEv, hLT⟩
    tclear * - hFin
    tmonotone
    unveil_temporal
    grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Relay]
  set_option veil.temporal.moduleAtoms true in
    trintro ⟨hFairInit, hFairMsg⟩ hEvAcc
    have hA := hass
    obtain ⟨hb, hinj, ⟨B0, hB0⟩, hAob, hBA, _⟩ := hA
    have hb' : ∀ n : node, (readFrom th).nodeIndex n < (readFrom th).nodeCount := hb
    have hinj' : ∀ n m : node, (readFrom th).nodeIndex n = (readFrom th).nodeIndex m → n = m := hinj
    have hB0' : ∀ N : node, (readFrom th).memberB N B0 = true → ¬ (readFrom th).faultC N = true ∧ ¬ (readFrom th).faultI N = true ∧ ¬ (readFrom th).faultS N = true ∧ ¬ (readFrom th).faultA N = true := hB0
    have hAob' : ∀ A : quorumA, ∃ N, (readFrom th).memberA N A = true ∧ ¬ (readFrom th).faultS N = true ∧ ¬ (readFrom th).faultA N = true := hAob
    have hBA' : ∀ B : quorumB, ∃ A : quorumA, ∀ N : node, (readFrom th).memberA N A = true → (readFrom th).memberB N B = true ∧ ¬ (readFrom th).faultI N = true ∧ ¬ (readFrom th).faultA N = true := hBA
    obtain ⟨A0, hA0⟩ := hBA' B0
    obtain ⟨N0, hN0A, hN0S, hN0A'⟩ := hAob' A0
    have hN0B : (readFrom th).memberB N0 B0 = true := (hA0 N0 hN0A).1
    have hN0c := hB0' N0 hN0B
    tclear hInit
    thave hSentMono : □ (∀ x y : node, ⌜ sentMsg x y ⌝ → ◯ ⌜ sentMsg x y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      rcases hNext with h' | h' | h' | h' | ⟨n, src, row, hfi, hsent, h1, h2, h3⟩ | h' | h' | h' | h'
      case inr.inr.inr.inr.inl =>
        by_cases hc : ∃ A, ∀ SRC, th.memberA SRC A = true → SRC = src ∨ s.rcvMsg SRC n = true
        · have h1' := h1 hc
          split_ifs at h3 <;> grind
        · push Not at hc
          have h2' := h2 hc
          split_ifs at h3 <;> grind
      all_goals (casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind)
    thave hRcvMono : □ (∀ x y : node, ⌜ ¬ faultS y ∧ ¬ faultA y ∧ rcvMsg x y ⌝ → ◯ ⌜ rcvMsg x y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind
    thave hAccMono : □ (∀ y : node, ⌜ ¬ faultS y ∧ ¬ faultA y ∧ accept y ⌝ → ◯ ⌜ accept y ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      clear hass
      casesm* _ ∨ _, Exists _, _ ∧ _ <;> (try split_ifs at *) <;> grind
    thave hRecv : ∀ m src : node, ⌜ Correct m ∧ sentMsg src m ⌝ ↝ ⌜ rcvMsg src m ⌝ by
      tintro m src
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono
      thave hSplit : ⌜ Correct m ∧ sentMsg src m ⌝ ⇒ (⌜ Correct m ∧ sentMsg src m ∧ ¬ rcvMsg src m ⌝ ∨ ⌜ rcvMsg src m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          clear hass
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          all_goals grind
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hAcc : ∀ (m src : node) (B : quorumB), ⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ⌝ ↝ ⌜ accept m ⌝ by
      tintro m src B
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono hAccMono
      thave hSplit : ⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ⌝ ⇒ (⌜ Correct m ∧ memberB src B ∧ sentMsg src m ∧ (∀ SRC : node, memberB SRC B → rcvMsg SRC m) ∧ ¬ accept m ⌝ ∨ ⌜ accept m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono hAccMono
          tmonotone
          unveil_temporal
          clear hass
          have hq : ∃ B', ∀ SRC, th.memberB SRC B' = true → SRC = src ∨ (¬src = SRC → s.rcvMsg SRC m = true) :=
            ⟨B, fun SRC hm => Or.inr (fun _ => h.2.2.2.1 SRC hm)⟩
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono hAccMono
          tmonotone
          unveil_temporal
          all_goals first
            | grind
            | (refine Or.inr (Or.inl ⟨?_, B, ?_⟩) <;> grind)
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hSend : ∀ (m src : node) (A : quorumA), ⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ⌝ ↝ ⌜ ∀ D : node, sentMsg m D ⌝ by
      tintro m src A
      tobtain hF := hFairMsg m src
      tclear * - hNext hF hSentMono hRcvMono
      thave hSplit : ⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ⌝ ⇒ (⌜ Correct m ∧ memberA src A ∧ sentMsg src m ∧ (∀ SRC : node, memberA SRC A → rcvMsg SRC m) ∧ ∃ D : node, ¬ sentMsg m D ⌝ ∨ ⌜ ∀ D : node, sentMsg m D ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSplit
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          trintro ⟨hP, hN⟩
          tclear hN
          unveil_temporal
          grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          clear hass
          have hq : ∃ A', ∀ SRC, th.memberA SRC A' = true → SRC = src ∨ (¬src = SRC → s.rcvMsg SRC m = true) :=
            ⟨A, fun SRC hm => Or.inr (fun _ => h.2.2.2.1 SRC hm)⟩
          casesm* _ ∧ _
          split_ifs at * <;> grind
        · tclear hSentMono hRcvMono
          tmonotone
          unveil_temporal
          all_goals first
            | grind
            | (refine Or.inr (Or.inr ⟨?_, A, ?_⟩) <;> grind)
      · tclear * -
        tapply Lentil.leads_to_refl
    thave hAQ : ◇ ∃ A : quorumA, ⌜ ∀ SRC : node, memberA SRC A → ∀ D : node, sentMsg SRC D ⌝ by
      thave h := Lentil.always_and_eventually ⟨hEvAcc, hInv⟩
      tclear * - h
      tmonotone
      unveil_temporal
      obtain ⟨⟨n, hn, hacc⟩, hI⟩ := h
      obtain ⟨_, hRS, _, hSym, hOAQ⟩ := hI
      obtain ⟨B, hB⟩ := hOAQ n ⟨hn.1, hn.2, hacc⟩
      obtain ⟨A, hA⟩ := hBA' B
      exact ⟨A, fun SRC hm D => by grind⟩
    trewrite [Lentil.eventually_exists] at hAQ
    trcases hAQ with ⟨A1, hA1⟩
    obtain ⟨s1, hs1A, hs1S, hs1A'⟩ := hAob' A1
    thave hAQS : ◇ □ ⌜ ∀ SRC : node, memberA SRC A1 → ∀ D : node, sentMsg SRC D ⌝ by
      thave hStab : □ (⌜ ∀ SRC : node, memberA SRC A1 → ∀ D : node, sentMsg SRC D ⌝ → ◯ ⌜ ∀ SRC : node, memberA SRC A1 → ∀ D : node, sentMsg SRC D ⌝) by
        tclear * - hSentMono
        tmonotone
        unveil_temporal
        grind
      tapply ea_of_stable
      tsplit_ands
      · tassumption
      · tassumption
    thave hC1 : ∀ x : node, ◇ □ ⌜ memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
      tintro x
      by_cases hx : (readFrom th).memberB x B0 = true
      · have hxc := hB0' x hx
        thave hRA : ∀ src : node, ◇ □ ⌜ memberA src A1 → rcvMsg src x ⌝ by
          tintro src
          by_cases hs : (readFrom th).memberA src A1 = true
          · thave hEv : ◇ ⌜ Correct x ∧ sentMsg src x ⌝ by
              tclear * - hAQS
              tapply ev_of_ea
              tmonotone
              unveil_temporal
              all_goals grind
            tobtain hLT := hRecv x src
            thave hStab : □ (⌜ rcvMsg src x ⌝ → ◯ ⌜ rcvMsg src x ⌝) by
              tclear * - hRcvMono
              tmonotone
              unveil_temporal
              grind
            thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
            tclear * - hEA
            tmonotone
            unveil_temporal
            grind
          · tapply ea_of_always
            tclear * -
            tmonotone
            unveil_temporal
            grind
        thave hRA2 : ◇ □ ⌜ ∀ src : node, memberA src A1 → rcvMsg src x ⌝ by
          thave h2 : ◇ □ ∀ src : node, ⌜ memberA src A1 → rcvMsg src x ⌝ by
            tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
            tassumption
          tclear * - h2
          tmonotone
          unveil_temporal
          grind
        thave hBoth := ea_and _ _ ⟨hRA2, hAQS⟩
        thave hEv : ◇ ⌜ Correct x ∧ memberA s1 A1 ∧ sentMsg s1 x ∧ (∀ SRC : node, memberA SRC A1 → rcvMsg SRC x) ⌝ by
          tclear * - hBoth
          tapply ev_of_ea
          tmonotone
          unveil_temporal
          all_goals grind
        tobtain hLT := hSend x s1 A1
        thave hStab : □ (⌜ ∀ D : node, sentMsg x D ⌝ → ◯ ⌜ ∀ D : node, sentMsg x D ⌝) by
          tclear * - hSentMono
          tmonotone
          unveil_temporal
          grind
        thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
        tclear * - hEA
        tmonotone
        unveil_temporal
        grind
      · tapply ea_of_always
        tclear * -
        tmonotone
        unveil_temporal
        grind
    thave hC2 : ◇ □ ⌜ ∀ x : node, memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
      thave h2 : ◇ □ ∀ x : node, ⌜ memberB x B0 → ∀ D : node, sentMsg x D ⌝ by
        tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
        tassumption
      tclear * - h2
      tmonotone
      unveil_temporal
      grind
    thave hAll : ∀ x : node, ◇ □ ⌜ Correct x → accept x ⌝ by
      tintro x
      by_cases hx : (¬ (readFrom th).faultC x = true ∧ ¬ (readFrom th).faultI x = true ∧ ¬ (readFrom th).faultS x = true ∧ ¬ (readFrom th).faultA x = true)
      · thave hRB : ∀ src : node, ◇ □ ⌜ memberB src B0 → rcvMsg src x ⌝ by
          tintro src
          by_cases hs : (readFrom th).memberB src B0 = true
          · thave hEv : ◇ ⌜ Correct x ∧ sentMsg src x ⌝ by
              tclear * - hC2
              tapply ev_of_ea
              tmonotone
              unveil_temporal
              all_goals grind
            tobtain hLT := hRecv x src
            thave hStab : □ (⌜ rcvMsg src x ⌝ → ◯ ⌜ rcvMsg src x ⌝) by
              tclear * - hRcvMono
              tmonotone
              unveil_temporal
              grind
            thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
            tclear * - hEA
            tmonotone
            unveil_temporal
            grind
          · tapply ea_of_always
            tclear * -
            tmonotone
            unveil_temporal
            grind
        thave hRB2 : ◇ □ ⌜ ∀ src : node, memberB src B0 → rcvMsg src x ⌝ by
          thave h2 : ◇ □ ∀ src : node, ⌜ memberB src B0 → rcvMsg src x ⌝ by
            tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
            tassumption
          tclear * - h2
          tmonotone
          unveil_temporal
          grind
        thave hBoth := ea_and _ _ ⟨hRB2, hC2⟩
        thave hEv : ◇ ⌜ Correct x ∧ memberB N0 B0 ∧ sentMsg N0 x ∧ (∀ SRC : node, memberB SRC B0 → rcvMsg SRC x) ⌝ by
          tclear * - hBoth
          tapply ev_of_ea
          tmonotone
          unveil_temporal
          all_goals grind
        tobtain hLT := hAcc x N0 B0
        thave hStab : □ (⌜ accept x ⌝ → ◯ ⌜ accept x ⌝) by
          tclear * - hAccMono
          tmonotone
          unveil_temporal
          grind
        thave hEA := ea_of_leads_to_stable _ _ ⟨hEv, hLT, hStab⟩
        tclear * - hEA
        tmonotone
        unveil_temporal
        grind
      · tapply ea_of_always
        tclear * -
        tmonotone
        unveil_temporal
        grind
    thave hAll2 : ◇ □ ⌜ ∀ x : node, Correct x → accept x ⌝ by
      thave h2 : ◇ □ ∀ x : node, ⌜ Correct x → accept x ⌝ by
        tapply ea_forall_of_index (readFrom th).nodeIndex (readFrom th).nodeCount hb' hinj' _
        tassumption
      tclear * - h2
      tmonotone
      unveil_temporal
      grind
    tclear * - hAll2
    tapply ev_of_ea
    tassumption

end IvyReliableBroadcast
