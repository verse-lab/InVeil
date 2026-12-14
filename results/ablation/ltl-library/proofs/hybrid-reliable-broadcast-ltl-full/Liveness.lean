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

-- lemma module TemporalGeneric
section
/-- A stable predicate that eventually holds eventually holds forever. -/
theorem stable_eventually_always {σ : Type} (p : Lentil.pred σ) :
    (□ (p → ◯ p) ∧ ◇ p) |-tl- (◇ □ p) := by
  tstart hstep hev
  tadvance hev
  tapply Lentil.now_weaken_to_eventually
  trewrite [Lentil.always_induction]
  tsplit_ands
  · tassumption
  · tassumption

/-- Finitely many `◇ □` facts combine, for a type injected into `[0, N)`. -/
theorem eventually_always_forall_of_index {σ α : Type} (P : α → Lentil.pred σ) (idx : α → Nat)
    (N : Nat) (hbound : ∀ x, idx x < N) (hinj : ∀ x y, idx x = idx y → x = y) :
    (∀ x, ◇ □ P x) |-tl- (◇ □ ∀ x, P x) := by
  have key : ∀ k : Nat, (∀ x, ◇ □ P x) |-tl- (◇ □ ∀ x, ⌞ idx x < k ⌟ → P x) := by
    intro k
    induction k with
    | zero =>
      tstart h
      tclear h
      tapply Lentil.now_weaken_to_eventually
      ttoggle_goal_under_always
      tintro x hx
      exact absurd hx (Nat.not_lt_zero _)
    | succ k ih =>
      tstart h
      thave hk := ih h
      by_cases hex : ∃ x, idx x = k
      · obtain ⟨x0, hx0⟩ := hex
        thave h0 := h x0
        thave hboth : ◇ □ ((∀ x, ⌞ idx x < k ⌟ → P x) ∧ P x0) by
          trewrite [Lentil.eventually_always_and_distrib]
          tsplit_ands
          · tassumption
          · tassumption
        tclear * - hboth
        tmonotone
        trcases hboth with ⟨hA, hB⟩
        tintro x hx
        by_cases hlt : idx x < k
        · tspecialize hA x hlt
          tassumption
        · have hxe : x = x0 := hinj x x0 (by omega)
          subst hxe
          tassumption
      · tclear * - hk
        tmonotone
        tintro x hx
        have hlt : idx x < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hl | hl
          · exact hl
          · exact absurd ⟨x, hl⟩ hex
        tspecialize hk x hlt
        tassumption
  tstart h
  thave hN := key N h
  tclear * - hN
  tmonotone
  tintro x
  tspecialize hN x (hbound x)
  tassumption

/-- WF1 in Lentil's `wf1` form (enabled or already done), with a curried conclusion. -/
theorem wf1_curried {σ : Type} {p q : Lentil.pred σ} (next a : Lentil.action σ) :
    ((p ∧ ⟨next⟩ ⇒ ◯ p ∨ ◯ q) ∧ (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q) ∧ (p ⇒ Enabled a ∨ q)) |-tl-
      (□ ⟨next⟩ → 𝒲ℱ a → p ↝ q) := by
  tstart h1 h2 h3
  tintro hnext hfair
  tapply Lentil.wf1 next a
  tsplit_ands
  all_goals tassumption

/-- An eventuality that leads to a stable predicate makes it hold eventually forever. -/
theorem leads_to_stable {σ : Type} (p q : Lentil.pred σ) :
    (◇ p ∧ (p ↝ q) ∧ □ (q → ◯ q)) |-tl- (◇ □ q) := by
  tstart hev hlt hst
  thave hq : ◇ q by
    tclear hst
    tadvance hev
    tunfold Lentil.leads_to at hlt
    treplace hlt := Lentil.always_weaken hlt
    tapply hlt hev
  tapply stable_eventually_always q ⟨hst, hq⟩

/-- `◇ □ p` gives `◇ p`. -/
theorem eventually_always_weaken {σ : Type} (p : Lentil.pred σ) :
    (◇ □ p) |-tl- (◇ p) := by
  tstart h
  tmonotone
  tapply Lentil.always_weaken h

/-- `◇ □ p` and `□ q` give `◇ □ (p ∧ q)`. -/
theorem eventually_always_and_always {σ : Type} (p q : Lentil.pred σ) :
    (◇ □ p ∧ □ q) |-tl- (◇ □ (p ∧ q)) := by
  tstart hp hq
  trewrite [Lentil.eventually_always_and_distrib]
  tsplit_ands
  · tassumption
  · tapply Lentil.now_weaken_to_eventually
    tassumption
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

-- Unforgeability (the model's safety property) in one state: an obedient acceptor N has a
-- B-quorum of receipts (ObAcc); that quorum holds an obedient sender (quorum assumptions), whose
-- message really was sent (ObRcv); so by SafeInv some obedient node received INIT.
derive [Unforgeability] from [ObRcv, ObAcc, SafeInv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module BcastStages
section
-- `sentMsg` never goes from true to false.
veil_temporal_lemma sentStable (s d : node) :
    (□ ⟨NextStep⟩) |-tl- (□ (⌜ sentMsg s d ⌝ → ◯ ⌜ sentMsg s d ⌝)) := by
  tstart hNext
  tmonotone
  unveil_temporal_wp
  case ReceiveMsg =>
    intro _
    split
    · intro _; exact h
    · exact h
  case ReceiveMsgC =>
    intro _ _
    split
    · intro _; exact h
    · exact h
  case ReceiveMsgI =>
    intro x _ _ h1 h2
    split
    · rename_i heq
      subst heq
      exact (Classical.em _).elim (fun hA => h1 hA d h) (fun hA => (h2 hA d).trans h)
    · exact h
  all_goals grind

-- An obedient receiver never loses a receipt.
veil_temporal_lemma rcvStable (s c : node) :
    (□ ⟨NextStep⟩) |-tl- (⌞ ¬ faultS c ∧ ¬ faultA c ⌟ → □ (⌜ rcvMsg s c ⌝ → ◯ ⌜ rcvMsg s c ⌝)) := by
  tstart hNext
  tintro hc
  tmonotone
  unveil_temporal_wp
  all_goals grind

-- A correct node that received INIT eventually sends to every node.
veil_temporal_lemma initSent (s d : node) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (⌜ NonstutteringInit s ⌝ ∧ ReceiveInit s)) |-tl-
      (⌞ ¬ faultC s ∧ ¬ faultI s ∧ ¬ faultS s ∧ ¬ faultA s ∧ rcvInit s ⌟ → ◇ ⌜ sentMsg s d ⌝) := by
  tstart hNext hF
  tintro hs
  thave hL : ¬ ⌜ sentMsg s d ⌝ ↝ ⌜ sentMsg s d ⌝ by
    trevert hNext hF
    tapply Lentil.wf1_original'
    tsplit_ands
    all_goals tmonotone
    all_goals unveil_temporal_wp
    all_goals first | grind | (intros; split <;> grind) | grind +splitImp
  tclear hNext hF
  tby_cases hsd : ⌜ sentMsg s d ⌝
  · tapply Lentil.now_weaken_to_eventually
    tassumption
  · tunfold Lentil.leads_to at hL
    treplace hL := Lentil.always_weaken hL
    tapply hL hsd

-- A correct receiver eventually receives every message sent to it.
veil_temporal_lemma recvLeads (c s : node) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (⌜ NonstutteringMsg c s ⌝ ∧ ReceiveMsg c s)) |-tl-
      (⌞ ¬ faultC c ∧ ¬ faultI c ∧ ¬ faultS c ∧ ¬ faultA c ⌟ → (⌜ sentMsg s c ⌝ ↝ ⌜ rcvMsg s c ⌝)) := by
  tstart hNext hF
  tintro hc
  thave_veil_temporal_lemma hS := sentStable s c hNext
  trevert hNext hF
  tapply wf1_curried
  tsplit_ands
  · tmonotone
    trintro ⟨hs, -⟩
    tleft
    tapply hS hs
  · tclear hS
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear hS
    tmonotone
    unveil_temporal
    all_goals grind

-- Once a message to a correct receiver is sent, its receipt eventually holds forever.
veil_temporal_lemma recvEA (c s : node) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (⌜ NonstutteringMsg c s ⌝ ∧ ReceiveMsg c s) ∧ ◇ ⌜ sentMsg s c ⌝) |-tl-
      (⌞ ¬ faultC c ∧ ¬ faultI c ∧ ¬ faultS c ∧ ¬ faultA c ⌟ → ◇ □ ⌜ rcvMsg s c ⌝) := by
  tstart hNext hF hEv
  tintro hc
  thave_veil_temporal_lemma hL := recvLeads c s ⟨hNext, hF⟩
  tspecialize hL hc
  thave_veil_temporal_lemma hS := rcvStable s c hNext
  tspecialize hS (And.intro hc.2.2.1 hc.2.2.2)
  tapply leads_to_stable _ _ ⟨hEv, hL, hS⟩
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Correctness]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [CorrB]
    tintro hFair hOb
    trcases hFair with ⟨hFI, hFM⟩
    thave hObP : ⌞ ∀ n : node, ¬ faultS n ∧ ¬ faultA n → rcvInit n ⌟ by
      tclear * - hOb
      unveil_temporal
      grind
    tpull_pure hObP
    obtain ⟨hb, hi, ⟨B0, hB0⟩, hAob, hBA, -⟩ := hass
    obtain ⟨A0, hA0⟩ := hBA B0
    obtain ⟨n0, hn0A, -⟩ := hAob A0
    have hn0B := (hA0 n0 hn0A).1
    have hn0C : ¬ (readFrom th : Theory node quorumA quorumB).faultC n0 = true ∧
        ¬ (readFrom th : Theory node quorumA quorumB).faultI n0 = true ∧
        ¬ (readFrom th : Theory node quorumA quorumB).faultS n0 = true ∧
        ¬ (readFrom th : Theory node quorumA quorumB).faultA n0 = true := hB0 n0 hn0B
    thave hEach : ∀ s : node, ◇ □ (⌞ memberB s B0 ⌟ → ⌜ rcvMsg s n0 ⌝) by
      tintro s
      by_cases hs : (readFrom th : Theory node quorumA quorumB).memberB s B0 = true
      · have hsC := hB0 s hs
        thave hF1 := hFI s
        thave hF2 := hFM n0 s
        thave_veil_temporal_lemma hSent := initSent s n0 ⟨hNext, hF1⟩
        tspecialize hSent (And.intro hsC.1 (And.intro hsC.2.1 (And.intro hsC.2.2.1 (And.intro hsC.2.2.2 (hObP s (And.intro hsC.2.2.1 hsC.2.2.2))))))
        thave_veil_temporal_lemma hEA := recvEA n0 s ⟨hNext, hF2, hSent⟩
        tspecialize hEA hn0C
        tclear * - hEA
        tmonotone
        tintro hm
        tassumption
      · tclear * -
        tapply Lentil.now_weaken_to_eventually
        ttoggle_goal_under_always
        tintro h
        exact absurd h hs
    thave hAll : ◇ □ ∀ s : node, (⌞ memberB s B0 ⌟ → ⌜ rcvMsg s n0 ⌝) by
      tapply eventually_always_forall_of_index _ (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hb hi
      tassumption
    thave hFin := eventually_always_and_always _ _ ⟨hAll, h_CorrB⟩
    treplace hFin := eventually_always_weaken _ hFin
    tclear * - hFin
    tmonotone
    unveil_temporal
    exact ⟨n0, hn0C, hFin.2 n0 hn0C ⟨B0, hFin.1⟩⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Relay]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [SymRow, ObRcv, ObAcc, CorrA, CorrB]
    tintro hFair hEv
    trcases hFair with ⟨hFI, hFM⟩
    thave hBAt : ⌞ ∀ B : quorumB, ∃ A : quorumA, ∀ N : node, memberA N A → memberB N B ∧ ¬ faultI N ∧ ¬ faultA N ⌟ by
      tprove_pure
      exact hass.2.2.2.2.1
    tpull_pure hBAt
    obtain ⟨hb, hi, ⟨B0, hB0⟩, -⟩ := hass
    thave hEvA : ◇ ∃ A : quorumA, ⌜ ∀ src : node, memberA src A → ∀ d : node, sentMsg src d ⌝ by
      thave h1 := Lentil.always_and_eventually ⟨hEv, h_SymRow⟩
      thave h2 := Lentil.always_and_eventually ⟨h1, h_ObRcv⟩
      thave h3 := Lentil.always_and_eventually ⟨h2, h_ObAcc⟩
      tclear * - h3
      tmonotone
      unveil_temporal
      obtain ⟨⟨⟨⟨n, hnO, hacc⟩, hSym⟩, hObR⟩, hObA⟩ := h3
      obtain ⟨bq, hbq⟩ := hObA n hnO hacc
      obtain ⟨A, hA⟩ := hBAt bq
      refine ⟨A, fun src hsrc d => ?_⟩
      obtain ⟨hmb, hI, hA'⟩ := hA src hsrc
      have hsent := hObR src n hnO (hbq src hmb)
      rcases hSym src ⟨hI, hA'⟩ with h | h
      · exact h d
      · exact absurd hsent (h n)
    trewrite [Lentil.eventually_exists] at hEvA
    trcases hEvA with ⟨A, hA⟩
    thave hSendAll : ∀ c : node, ⌞ ¬ faultC c ∧ ¬ faultI c ∧ ¬ faultS c ∧ ¬ faultA c ⌟ → ◇ □ ⌜ ∀ d : node, sentMsg c d ⌝ by
      tintro c hc
      thave hEachA : ∀ src : node, ◇ □ (⌞ memberA src A ⌟ → ⌜ rcvMsg src c ⌝) by
        tintro src
        by_cases hsrc : (readFrom th : Theory node quorumA quorumB).memberA src A = true
        · thave hSent : ◇ ⌜ sentMsg src c ⌝ by
            tclear * - hA
            tmonotone
            unveil_temporal
            exact hA src hsrc c
          thave hF2 := hFM c src
          thave_veil_temporal_lemma hEA := recvEA c src ⟨hNext, hF2, hSent⟩
          tspecialize hEA hc
          tclear * - hEA
          tmonotone
          tintro hm
          tassumption
        · tclear * -
          tapply Lentil.now_weaken_to_eventually
          ttoggle_goal_under_always
          tintro h
          exact absurd h hsrc
      thave hAllA : ◇ □ ∀ src : node, (⌞ memberA src A ⌟ → ⌜ rcvMsg src c ⌝) by
        tapply eventually_always_forall_of_index _ (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hb hi
        tassumption
      thave hFin := eventually_always_and_always _ _ ⟨hAllA, h_CorrA⟩
      tclear * - hFin
      tmonotone
      unveil_temporal
      exact hFin.2 c hc ⟨A, hFin.1⟩ d
    thave hAcc : ∀ c : node, ◇ □ (⌞ ¬ faultC c ∧ ¬ faultI c ∧ ¬ faultS c ∧ ¬ faultA c ⌟ → ⌜ accept c ⌝) by
      tintro c
      by_cases hc : ¬ (readFrom th : Theory node quorumA quorumB).faultC c = true ∧
          ¬ (readFrom th : Theory node quorumA quorumB).faultI c = true ∧
          ¬ (readFrom th : Theory node quorumA quorumB).faultS c = true ∧
          ¬ (readFrom th : Theory node quorumA quorumB).faultA c = true
      · thave hEachB : ∀ s : node, ◇ □ (⌞ memberB s B0 ⌟ → ⌜ rcvMsg s c ⌝) by
          tintro s
          by_cases hs : (readFrom th : Theory node quorumA quorumB).memberB s B0 = true
          · have hsC := hB0 s hs
            thave hSA := hSendAll s
            tspecialize hSA hsC
            treplace hSA := eventually_always_weaken _ hSA
            thave hSent : ◇ ⌜ sentMsg s c ⌝ by
              tclear * - hSA
              tmonotone
              unveil_temporal
              exact hSA c
            thave hF2 := hFM c s
            thave_veil_temporal_lemma hEA := recvEA c s ⟨hNext, hF2, hSent⟩
            tspecialize hEA hc
            tclear * - hEA
            tmonotone
            tintro hm
            tassumption
          · tclear * -
            tapply Lentil.now_weaken_to_eventually
            ttoggle_goal_under_always
            tintro h
            exact absurd h hs
        thave hAllB : ◇ □ ∀ s : node, (⌞ memberB s B0 ⌟ → ⌜ rcvMsg s c ⌝) by
          tapply eventually_always_forall_of_index _ (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hb hi
          tassumption
        thave hFin := eventually_always_and_always _ _ ⟨hAllB, h_CorrB⟩
        tclear * - hFin
        tmonotone
        tintro hm
        unveil_temporal
        exact hFin.2 c hc ⟨B0, hFin.1⟩
      · tclear * -
        tapply Lentil.now_weaken_to_eventually
        ttoggle_goal_under_always
        tintro h
        exact absurd h hc
    thave hAllAcc : ◇ □ ∀ c : node, (⌞ ¬ faultC c ∧ ¬ faultI c ∧ ¬ faultS c ∧ ¬ faultA c ⌟ → ⌜ accept c ⌝) by
      tapply eventually_always_forall_of_index _ (readFrom th : Theory node quorumA quorumB).nodeIndex (readFrom th : Theory node quorumA quorumB).nodeCount hb hi
      tassumption
    treplace hAllAcc := eventually_always_weaken _ hAllAcc
    tclear * - hAllAcc
    tmonotone
    unveil_temporal
    exact hAllAcc n h

end IvyReliableBroadcast
