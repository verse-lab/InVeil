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

veil module CRDTGossip

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type node

immutable relation inNode : node → Bool
immutable individual numNodes : Nat
immutable function nodeIndex : node → Nat

function counter : node → node → Int

#gen_state

assumption [finiteNodeRange] ∀ n, inNode n → nodeIndex n < numNodes
assumption [finiteNodeInjection]
  ∀ n o, inNode n ∧ inNode o ∧ nodeIndex n = nodeIndex o → n = o

after_init {
  let initial : (node → node → Int) :|
    ∀ n o, ¬ inNode n ∨ ¬ inNode o → initial n o = 0
  counter N O := initial N O
}

procedure gossipUpdate (n : node) (o : node) {
  counter o V := if inNode V then
    (if counter n V > counter o V then counter n V else counter o V)
    else counter o V
}

action Gossip (n : node) (o : node) {
  require inNode n ∧ inNode o
  gossipUpdate n o
}

ghost relation Agreeing :=
  ∀ n o v, inNode n → inNode o → inNode v → counter n v = counter o v

action GossipMove (n : node) (o : node) {
  require inNode n ∧ inNode o
  require ∃ v, inNode v ∧ counter n v > counter o v
  gossipUpdate n o
}

action stutter { pure () }

temporal (only := verify) [OGLiveness]
  (□ ⌜ ∀ n o, inNode n → inNode o → 0 ≤ counter n o ∧ counter o n ≤ counter n n ⌝ ∧
    □ (∀ n : node, ∀ o : node, 𝒲ℱ (GossipMove n o))) →
    ◇ ⌜ Agreeing ⌝

-- The model declares no safety clause: the baseline only carries the cheap,
-- inductive representation fact below (the temporal proof of OGLiveness needs
-- no helper invariant; its bound comes from the goal's own premise).
-- Representation: entries outside in-node × in-node are never written.
invariant [outsideZero] (¬ inNode N ∨ ¬ inNode O) → counter N O = 0
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/finitemonotonic-crdt-gossip/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

-- lemma module GossipRank
section
/-- Combined index of an ordered pair of node indices below `N`. -/
def pairIdx (N a b : Nat) : Nat := a * N + b

/-- A bound on every combined index of indices below `N`. -/
def pairBound (N : Nat) : Nat := N * N

theorem pairIdx_lt (N a b : Nat) (ha : a < N) (hb : b < N) : pairIdx N a b < pairBound N := by
  unfold pairIdx pairBound
  have h1 : a * N + b < a * N + N := Nat.add_lt_add_left hb _
  have h2 : a * N + N = (a + 1) * N := (Nat.succ_mul a N).symm
  have h3 : (a + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha
  omega

theorem pairIdx_inj (N a b c d : Nat) (hb : b < N) (hd : d < N)
    (h : pairIdx N a b = pairIdx N c d) : a = c ∧ b = d := by
  unfold pairIdx at h
  have hN : 0 < N := by omega
  have h1 : (a * N + b) / N = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (c * N + d) / N = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hd, Nat.zero_add]
  have hac : a = c := by rw [← h1, ← h2, h]
  subst hac
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Stage `k` of the liveness argument: every in-node pair `(o, v)` whose
combined index is below `k` is settled, `counter o v = counter v v`. -/
def settledBelow {node : Type} (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat)
    (counter : node → node → Int) (k : Nat) : Prop :=
  ∀ o v, inNode o = true → inNode v = true → pairIdx N (nodeIndex o) (nodeIndex v) < k →
    counter o v = counter v v

/-- WF1 whose enabledness obligation may instead reach the target. -/
theorem wf1_enabled_or {σ : Type} {p q : Lentil.pred σ} (next a : Lentil.action σ) :
    ((p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)) ∧
     ((p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q)) ∧
     ((p ⇒ Enabled a ∨ q))) |-tl- (□ ⟨next⟩ ∧ 𝒲ℱ a → p ↝ q) := by
  tstart hpuntilq haq henable
  trintro ⟨hnext, hfair⟩
  tapply Lentil.wf1 (next := next) (a := a)
  tsplit_ands
  · rw [Lentil.later_or] ; tapply hpuntilq
  · tapply haq
  · tapply henable
  · tapply hnext
  · tapply hfair
end

-- lemma module GossipSteps
section
theorem settled_gossip {node : Type} [DecidableEq node]
    (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat)
    (c c' : node → node → Int) (k : Nat) (n m : node)
    (hB : ∀ (x y : node), inNode x = true → inNode y = true → 0 ≤ c x y ∧ c y x ≤ c x x)
    (hn : inNode n = true)
    (hup : ∀ (x y : node),
      (if m = x then
        (if inNode y = true then (if c n y > c m y then c n y else c m y) else c m y)
       else c x y) = c' x y)
    (hS : settledBelow inNode nodeIndex N c k) :
    settledBelow inNode nodeIndex N c' k := by
  intro o' v' ho' hv' hlt
  have h1 := hS o' v' ho' hv' hlt
  have h2 := (hB v' n hv' hn).2
  rw [← hup o' v', ← hup v' v']
  by_cases hmo : m = o' <;> by_cases hmv : m = v'
  · subst hmo; subst hmv; simp [hv']
  · subst hmo; simp [hmv, hv']; omega
  · subst hmv; simp [hmo, hv']; omega
  · simp [hmo, hmv]; omega

theorem gossipMove_settles {node : Type} [DecidableEq node]
    (inNode : node → Bool) (c c' : node → node → Int) (o v : node)
    (hB : ∀ (x y : node), inNode x = true → inNode y = true → 0 ≤ c x y ∧ c y x ≤ c x x)
    (hv : inNode v = true) (ho : inNode o = true)
    (hup : ∀ (x y : node),
      (if o = x then
        (if inNode y = true then (if c v y > c o y then c v y else c o y) else c o y)
       else c x y) = c' x y) :
    c' o v = c' v v := by
  have h1 := (hB v o hv ho).2
  rw [← hup o v, ← hup v v]
  by_cases hov : o = v
  · subst hov; rfl
  · simp [hov, hv]; omega

theorem settled_succ {node : Type}
    (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat)
    (c : node → node → Int) (k : Nat) (o v : node)
    (hR : ∀ (n : node), inNode n = true → nodeIndex n < N)
    (hI : ∀ (n o : node), inNode n = true ∧ inNode o = true ∧ nodeIndex n = nodeIndex o → n = o)
    (ho : inNode o = true) (hv : inNode v = true)
    (hk : pairIdx N (nodeIndex o) (nodeIndex v) = k)
    (hS : settledBelow inNode nodeIndex N c k)
    (hov : c o v = c v v) :
    settledBelow inNode nodeIndex N c (k + 1) := by
  intro o' v' ho' hv' hlt
  by_cases hlt' : pairIdx N (nodeIndex o') (nodeIndex v') < k
  · exact hS o' v' ho' hv' hlt'
  · have heq : pairIdx N (nodeIndex o') (nodeIndex v') = pairIdx N (nodeIndex o) (nodeIndex v) := by
      omega
    obtain ⟨e1, e2⟩ := pairIdx_inj N _ _ _ _ (hR v' hv') (hR v hv) heq
    have a := hI o' o ⟨ho', ho, e1⟩
    have b := hI v' v ⟨hv', hv, e2⟩
    subst a; subst b
    exact hov

theorem settled_succ_of_none {node : Type}
    (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat)
    (c : node → node → Int) (k : Nat)
    (hnone : ¬ ∃ o v, inNode o = true ∧ inNode v = true ∧ pairIdx N (nodeIndex o) (nodeIndex v) = k)
    (hS : settledBelow inNode nodeIndex N c k) :
    settledBelow inNode nodeIndex N c (k + 1) := by
  intro o' v' ho' hv' hlt
  by_cases hlt' : pairIdx N (nodeIndex o') (nodeIndex v') < k
  · exact hS o' v' ho' hv' hlt'
  · exact absurd ⟨o', v', ho', hv', by omega⟩ hnone

theorem agree_of_settled {node : Type}
    (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat)
    (c : node → node → Int) (k : Nat)
    (hR : ∀ (n : node), inNode n = true → nodeIndex n < N)
    (hk : pairBound N ≤ k)
    (hS : settledBelow inNode nodeIndex N c k) :
    ∀ (n o v : node), inNode n = true → inNode o = true → inNode v = true → c n v = c o v := by
  intro n o v hn ho hv
  have a := hS n v hn hv (lt_of_lt_of_le (pairIdx_lt N _ _ (hR n hn) (hR v hv)) hk)
  have b := hS o v ho hv (lt_of_lt_of_le (pairIdx_lt N _ _ (hR o ho) (hR v hv)) hk)
  rw [a, b]

theorem pair_lt_bound {node : Type}
    (inNode : node → Bool) (nodeIndex : node → Nat) (N : Nat) (o v : node)
    (hR : ∀ (n : node), inNode n = true → nodeIndex n < N)
    (ho : inNode o = true) (hv : inNode v = true) :
    pairIdx N (nodeIndex o) (nodeIndex v) < pairBound N :=
  pairIdx_lt N _ _ (hR o ho) (hR v hv)
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [OGLiveness]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    trintro ⟨hB, hFair⟩
    tsimp only [Lentil.always_forall] at hFair
    have hR : ∀ n, (readFrom th).inNode n = true → (readFrom th).nodeIndex n < (readFrom th).numNodes := hass.1
    thave hLat : ∀ k : Nat, ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter k ⌝ ↝ ⌜ Agreeing (th := readFrom th) ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (fun d c => pairBound (readFrom th).numNodes - d < pairBound (readFrom th).numNodes - c) from InvImage.wf (fun c => pairBound (readFrom th).numNodes - c) Nat.lt_wfRel.wf)
      tintro k
      by_cases hex : ∃ o v, (readFrom th).inNode o = true ∧ (readFrom th).inNode v = true ∧ pairIdx (readFrom th).numNodes ((readFrom th).nodeIndex o) ((readFrom th).nodeIndex v) = k
      · obtain ⟨o, v, ho, hv, hk⟩ := hex
        have hkK : k < pairBound (readFrom th).numNodes := hk ▸ pair_lt_bound _ _ _ o v hR ho hv
        thave hStep : ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter k ⌝ ↝ ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter (k + 1) ⌝ by
          tobtain hF := hFair v o
          treplace hF := Lentil.always_weaken hF
          tclear * - hNext hB hF
          trevert hNext hF
          trewrite [← Lentil.and_imp]
          tapply wf1_enabled_or
          tsplit_ands
          · tmonotone
            unveil_temporal
            left
            rcases h_1 with ⟨n, m, hn, hm, hup⟩ | ⟨n, m, hn, hm, -, hup⟩ | hup
            · exact settled_gossip _ _ _ _ _ _ n m hB hn hup h
            · exact settled_gossip _ _ _ _ _ _ n m hB hn hup h
            · intro o' v' ho' hv' hlt
              rw [← hup o' v', ← hup v' v']
              exact h o' v' ho' hv' hlt
          · tmonotone
            unveil_temporal
            obtain ⟨-, -, -, hup⟩ := h_2
            exact settled_succ _ _ _ _ _ o v hass.1 hass.2 ho hv hk (settled_gossip _ _ _ _ _ _ v o hB hv hup h) (gossipMove_settles _ _ _ o v hB hv ho hup)
          · tmonotone
            unveil_temporal
            rcases lt_or_eq_of_le (hB v o hv ho).2 with hlt | heq
            · exact Or.inl ⟨hv, ho, v, hv, hlt⟩
            · exact Or.inr (settled_succ _ _ _ _ _ o v hass.1 hass.2 ho hv hk h heq)
        thave hPre : ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter k ⌝ ⇒ ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter k ⌝ by
          tclear * -
          tmonotone
          tintro h
          tassumption
        thave hPost : ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter (k + 1) ⌝ ⇒ (⌜ Agreeing (th := readFrom th) ⌝ ∨ ∃ d, ⌞ pairBound (readFrom th).numNodes - d < pairBound (readFrom th).numNodes - k ⌟ ∧ ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter d ⌝) by
          tclear * -
          tmonotone
          tintro h
          tright
          texists (k + 1)
          tsplit_ands
          · tprove_pure
            omega
          · tassumption
        tapply Lentil.leads_to_conseq hPre hPost hStep
      · by_cases hkK : k < pairBound (readFrom th).numNodes
        · tclear * -
          tmonotone
          tintro hS
          tapply Lentil.now_weaken_to_eventually
          tright
          texists (k + 1)
          tsplit_ands
          · tprove_pure
            omega
          · trevert hS
            unveil_temporal
            exact settled_succ_of_none _ _ _ _ _ hex h
        · tclear * -
          tmonotone
          tintro hS
          tapply Lentil.now_weaken_to_eventually
          tleft
          trevert hS
          unveil_temporal
          exact agree_of_settled _ _ _ _ _ hass.1 (Nat.le_of_not_lt hkK) h _ _ _
    thave hStart : ⌜ settledBelow (readFrom th).inNode (readFrom th).nodeIndex (readFrom th).numNodes counter 0 ⌝ by
      tclear * -
      unveil_temporal
      intro o v _ _ h
      exact absurd h (Nat.not_lt_zero _)
    tspecialize hLat 0
    treplace hLat := Lentil.always_weaken hLat
    tapply hLat hStart

end CRDTGossip
