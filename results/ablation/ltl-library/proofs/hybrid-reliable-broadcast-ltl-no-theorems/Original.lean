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

-- lemma module TLGeneric
section
theorem tl_wf1 {σ : Type} {p q : Lentil.pred σ} {a : Lentil.action σ} :
    (𝒲ℱ a ∧ □ (p → ◯ p ∨ ◯ q) ∧ □ (p ∧ ⟨ a ⟩ → ◯ q) ∧ □ (p → Enabled a)) |-tl- (p ↝ q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.tl_or,
    Lentil.later, Lentil.action_pred, Lentil.leads_to, Lentil.eventually, Lentil.tl_enabled,
    Lentil.state_pred] at h ⊢
  obtain ⟨hwf, hstep, hprog, hen⟩ := h
  intro k hp
  by_contra hnq
  have hnq' : ∀ m, ¬ q e (i + k + m) := fun m hm => hnq ⟨m, hm⟩
  have hall : ∀ m, p e (i + (k + m)) := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      rcases hstep (k + m) ih with h1 | h1
      · simpa [Nat.add_assoc] using h1
      · exact absurd (by simpa [Nat.add_assoc] using h1) (hnq' (m + 1))
  obtain ⟨m, hm⟩ := hwf k (fun m => by simpa [Nat.add_assoc] using hen (k + m) (hall m))
  have := hprog (k + m) ⟨hall m, by simpa [Nat.add_assoc] using hm⟩
  exact hnq' (m + 1) (by simpa [Nat.add_assoc] using this)

theorem tl_leads_to_trans {σ : Type} {p q r : Lentil.pred σ} :
    ((p ↝ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.leads_to,
    Lentil.eventually] at h ⊢
  obtain ⟨h1, h2⟩ := h
  intro k hp
  obtain ⟨m, hm⟩ := h1 k hp
  obtain ⟨m', hm'⟩ := h2 (k + m) (by simpa [Nat.add_assoc] using hm)
  exact ⟨m + m', by simpa [Nat.add_assoc] using hm'⟩

theorem tl_leads_to_eventually {σ : Type} {p q : Lentil.pred σ} :
    ((p ↝ q) ∧ ◇ p) |-tl- (◇ q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.leads_to,
    Lentil.eventually] at h ⊢
  obtain ⟨h1, k, hk⟩ := h
  obtain ⟨m, hm⟩ := h1 k hk
  exact ⟨k + m, by simpa [Nat.add_assoc] using hm⟩

theorem tl_leads_to_of_not {σ : Type} {p q : Lentil.pred σ} :
    ((p ∧ ¬ q) ↝ q) |-tl- (p ↝ q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.tl_not, Lentil.always, Lentil.tl_implies, Lentil.leads_to,
    Lentil.eventually] at h ⊢
  intro k hp
  by_cases hq : q e (i + k)
  · exact ⟨0, by simpa using hq⟩
  · exact h k ⟨hp, hq⟩

theorem tl_leads_to_weaken {σ : Type} {p p' q q' : Lentil.pred σ} :
    (□ (p' → p) ∧ (p ↝ q) ∧ □ (q → q')) |-tl- (p' ↝ q') := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.leads_to,
    Lentil.eventually] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  intro k hp
  obtain ⟨m, hm⟩ := h2 k (h1 k hp)
  exact ⟨m, by simpa [Nat.add_assoc] using h3 (k + m) (by simpa [Nat.add_assoc] using hm)⟩

theorem tl_stable_eventually_always {σ : Type} {p : Lentil.pred σ} :
    (□ (p → ◯ p) ∧ ◇ p) |-tl- (◇ □ p) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.later,
    Lentil.eventually] at h ⊢
  obtain ⟨hs, k, hk⟩ := h
  refine ⟨k, fun m => ?_⟩
  induction m with
  | zero => simpa using hk
  | succ m ih => simpa [Nat.add_assoc] using hs (k + m) (by simpa [Nat.add_assoc] using ih)

theorem tl_eventually_always_eventually {σ : Type} {p : Lentil.pred σ} :
    (◇ □ p) |-tl- (◇ p) := by
  intro e i h
  simp only [Lentil.always, Lentil.eventually] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simpa using hk 0⟩

theorem tl_eventually_always_forall_of_bounded {σ : Type} {ι : Type} (f : ι → Nat) (N : Nat)
    (hinj : ∀ x y, f x = f y → x = y) (hbound : ∀ x, f x < N) {P : ι → Lentil.pred σ} :
    (∀ x, ◇ □ P x) |-tl- (◇ □ (∀ x, P x)) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.always, Lentil.eventually] at h ⊢
  have key : ∀ K, ∃ k, ∀ m x, f x < K → P x e (i + k + m) := by
    intro K
    induction K with
    | zero => exact ⟨0, fun m x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ K ih =>
      obtain ⟨k1, hk1⟩ := ih
      by_cases hex : ∃ x0, f x0 = K
      · obtain ⟨x0, hx0⟩ := hex
        obtain ⟨k2, hk2⟩ := h x0
        refine ⟨k1 + k2, fun m x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
        · have := hk1 (k2 + m) x hlt
          have e1 : i + k1 + (k2 + m) = i + (k1 + k2) + m := by omega
          rw [e1] at this
          exact this
        · have hxx : x = x0 := hinj x x0 (by omega)
          subst hxx
          have := hk2 (k1 + m)
          have e1 : i + k2 + (k1 + m) = i + (k1 + k2) + m := by omega
          rw [e1] at this
          exact this
      · refine ⟨k1, fun m x hx => ?_⟩
        have : f x < K := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
          · exact hlt
          · exact absurd ⟨x, heq⟩ hex
        exact hk1 m x this
  obtain ⟨k, hk⟩ := key N
  exact ⟨k, fun m x => hk m x (hbound x)⟩

theorem tl_eventually_of_leads_to_not {σ : Type} {q : Lentil.pred σ} :
    ((¬ q) ↝ q) |-tl- (◇ q) := by
  intro e i h
  simp only [Lentil.tl_not, Lentil.always, Lentil.tl_implies, Lentil.leads_to,
    Lentil.eventually] at h ⊢
  by_cases hq : q e i
  · exact ⟨0, by simpa using hq⟩
  · obtain ⟨m, hm⟩ := h 0 (by simpa using hq)
    exact ⟨m, by simpa using hm⟩

theorem tl_eventually_mono_always {σ : Type} {p q : Lentil.pred σ} :
    (◇ p ∧ □ (p → q)) |-tl- (◇ q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h ⊢
  obtain ⟨⟨k, hk⟩, himp⟩ := h
  exact ⟨k, himp k hk⟩

theorem tl_eventually_always_mono_always {σ : Type} {p q : Lentil.pred σ} :
    (◇ □ p ∧ □ (p → q)) |-tl- (◇ □ q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h ⊢
  obtain ⟨⟨k, hk⟩, himp⟩ := h
  refine ⟨k, fun m => ?_⟩
  have := himp (k + m) (by simpa [Nat.add_assoc] using hk m)
  simpa [Nat.add_assoc] using this

theorem tl_always_eventually_always {σ : Type} {p : Lentil.pred σ} :
    (□ p) |-tl- (◇ □ p) := by
  intro e i h
  simp only [Lentil.always, Lentil.eventually] at h ⊢
  exact ⟨0, fun m => by simpa using h m⟩

theorem tl_eventually_state_exists {σ : Type} {ι : Type} {P : ι → σ → Prop} :
    (◇ ⌜ fun s => ∃ x, P x s ⌝) |-tl- (∃ x, ◇ ⌜ P x ⌝) := by
  intro e i h
  simp only [Lentil.tl_exists, Lentil.eventually, Lentil.state_pred] at h ⊢
  obtain ⟨k, x, hx⟩ := h
  exact ⟨x, k, hx⟩

theorem tl_eventually_always_state_forall {σ : Type} {ι : Type} (f : ι → Nat) (N : Nat)
    (hinj : ∀ x y, f x = f y → x = y) (hbound : ∀ x, f x < N) {P : ι → σ → Prop} :
    (∀ x, ◇ □ ⌜ P x ⌝) |-tl- (◇ □ ⌜ fun s => ∀ x, P x s ⌝) := by
  intro e i h
  have := tl_eventually_always_forall_of_bounded f N hinj hbound (P := fun x => Lentil.state_pred (P x)) e i h
  simpa [Lentil.tl_forall, Lentil.always, Lentil.eventually, Lentil.state_pred] using this

theorem tl_eventually_always_state_forall_mem {σ : Type} {ι : Type} (f : ι → Nat) (N : Nat)
    (hinj : ∀ x y, f x = f y → x = y) (hbound : ∀ x, f x < N) {M : ι → Prop}
    {P : ι → σ → Prop} :
    (∀ x, ⌞ M x ⌟ → ◇ □ ⌜ P x ⌝) |-tl- (◇ □ ⌜ fun s => ∀ x, M x → P x s ⌝) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.tl_implies, Lentil.pure_pred, Lentil.state_pred,
    Lentil.always, Lentil.eventually] at h
  have h' : ∀ x, ∃ k, ∀ m, (M x → P x (e (i + k + m))) := by
    intro x
    by_cases hx : M x
    · obtain ⟨k, hk⟩ := h x hx
      exact ⟨k, fun m _ => hk m⟩
    · exact ⟨0, fun m hm => absurd hm hx⟩
  have := tl_eventually_always_forall_of_bounded f N hinj hbound
    (P := fun x => Lentil.state_pred (fun s => M x → P x s)) e i
    (by simpa [Lentil.tl_forall, Lentil.always, Lentil.eventually, Lentil.state_pred] using h')
  simpa [Lentil.tl_forall, Lentil.always, Lentil.eventually, Lentil.state_pred] using this

theorem tl_eventually_pure {σ : Type} {P : Prop} :
    (◇ ⌜ fun (_ : σ) => P ⌝) |-tl- (⌞ P ⌟) := by
  intro e i h
  simp only [Lentil.eventually, Lentil.pure_pred, Lentil.state_pred] at h ⊢
  obtain ⟨_, hk⟩ := h
  exact hk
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

-- The model's safety property, from the given clauses in one state: an obedient
-- acceptor has a B quorum of receipts (ObAcc); that B quorum contains an A quorum
-- (assumption), which has an obedient member whose message was sent (ObRcv), so
-- SafeInv's premise fails.
derive [Unforgeability] from [ObRcv, ObAcc, SafeInv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module HRBStep
section
veil_temporal_lemma hrb_sent_mono (s d : node)
    (hs : ¬ (readFrom th).faultI s = true ∧ ¬ (readFrom th).faultA s = true) :
    (□ ⟨NextStep⟩) |-tl- (□ (⌜ sentMsg s d ⌝ → ◯ ⌜ sentMsg s d ⌝)) := by
  tstart hNext
  tmonotone
  unveil_temporal_wp
  all_goals ((try split_ifs at *) <;> grind)

veil_temporal_lemma hrb_rcv_mono (s d : node)
    (hd : ¬ (readFrom th).faultS d = true ∧ ¬ (readFrom th).faultA d = true) :
    (□ ⟨NextStep⟩) |-tl- (□ (⌜ rcvMsg s d ⌝ → ◯ ⌜ rcvMsg s d ⌝)) := by
  tstart hNext
  tmonotone
  unveil_temporal_wp
  all_goals (first | grind | ((try split_ifs at *) <;> grind))

veil_temporal_lemma hrb_send_all (n : node)
    (hn : ¬ (readFrom th).faultC n = true ∧ ¬ (readFrom th).faultI n = true ∧
      ¬ (readFrom th).faultS n = true ∧ ¬ (readFrom th).faultA n = true)
    (hi : (readFrom th).rcvInit n = true) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (⌜ NonstutteringInit n ⌝ ∧ ReceiveInit n)) |-tl-
      (◇ ⌜ ∀ d, sentMsg n d ⌝) := by
  tstart hNext hF
  tapply tl_eventually_of_leads_to_not
  tapply tl_wf1
  tsplit_ands
  · tassumption
  · tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma hrb_rcv_one (n s : node)
    (hn : ¬ (readFrom th).faultC n = true ∧ ¬ (readFrom th).faultI n = true ∧
      ¬ (readFrom th).faultS n = true ∧ ¬ (readFrom th).faultA n = true)
    (hs : ¬ (readFrom th).faultI s = true ∧ ¬ (readFrom th).faultA s = true) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (⌜ NonstutteringMsg n s ⌝ ∧ ReceiveMsg n s)) |-tl-
      (⌜ sentMsg s n ⌝ ↝ ⌜ rcvMsg s n ⌝) := by
  tstart hNext hF
  tapply tl_leads_to_of_not
  tapply tl_wf1
  tsplit_ands
  · tassumption
  · thave_veil_temporal_lemma hM := hrb_sent_mono s n hs hNext
    tclear * - hM
    tmonotone
    unveil_temporal
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals (first | grind | ((try split_ifs at *) <;> grind))
  · tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
end

-- lemma module HRBQuorum
section
veil_temporal_lemma hrb_quorum_rcv (M : node → Prop) (c : node)
    (hc : ¬ (readFrom th).faultC c = true ∧ ¬ (readFrom th).faultI c = true ∧
      ¬ (readFrom th).faultS c = true ∧ ¬ (readFrom th).faultA c = true)
    (hM : ∀ src, M src → ¬ (readFrom th).faultI src = true ∧ ¬ (readFrom th).faultA src = true)
    (hinj : ∀ x y, (readFrom th).nodeIndex x = (readFrom th).nodeIndex y → x = y)
    (hbound : ∀ x, (readFrom th).nodeIndex x < (readFrom th).nodeCount) :
    (□ ⟨NextStep⟩ ∧ (∀ s, 𝒲ℱ (⌜ NonstutteringMsg c s ⌝ ∧ ReceiveMsg c s)) ∧
      (∀ src, ⌞ M src ⌟ → ◇ ⌜ sentMsg src c ⌝)) |-tl-
    (◇ □ ⌜ ∀ src, M src → rcvMsg src c ⌝) := by
  tstart hNext hF hS
  tapply tl_eventually_always_state_forall_mem (fun x => (readFrom th).nodeIndex x)
    (readFrom th).nodeCount hinj hbound
  tintro src hm
  thave hS1 := hS src hm
  thave hF1 := hF src
  thave_veil_temporal_lemma hL := hrb_rcv_one c src hc (hM src hm) ⟨hNext, hF1⟩
  thave hR := tl_leads_to_eventually ⟨hL, hS1⟩
  thave_veil_temporal_lemma hMono := hrb_rcv_mono src c ⟨hc.2.2.1, hc.2.2.2⟩ hNext
  thave hRR := tl_stable_eventually_always ⟨hMono, hR⟩
  tassumption
end

#shrink_vc_premises "results/ablation/ltl-library/proofs/hybrid-reliable-broadcast-ltl-no-theorems/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyReliableBroadcast
