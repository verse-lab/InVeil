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

veil module CRDT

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
  counter N O := 0
}

action Increment (n : node) {
  require inNode n
  counter n n := counter n n + 1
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

temporal (only := verify) [Monotonicity]
  ∀ n : node, ∀ o : node, ∀ previous : Int,
    □ (⌜ inNode n ∧ inNode o ∧ counter n o = previous ⌝ →
      ◯ ⌜ previous ≤ counter n o ⌝)

temporal (only := verify) [Convergence]
  ((∀ n : node, ∀ o : node, 𝒲ℱ (GossipMove n o)) ∧
    ◇ □ (⟨ Gossip ⟩ ∨ ⟨ stutter ⟩)) →
    □ ◇ ⌜ Agreeing ⌝

-- lemma module CRDTFinite
section
theorem crdt_finite_nodes {node : Type} (inNode : node → Bool) (numNodes : Nat) (nodeIndex : node → Nat)
    (h1 : ∀ n, inNode n = true → nodeIndex n < numNodes)
    (h2 : ∀ n o, inNode n = true ∧ inNode o = true ∧ nodeIndex n = nodeIndex o → n = o) :
    ∃ L : List node, ∀ n, n ∈ L ↔ inNode n = true := by
  have hfin : Set.Finite {n | inNode n = true} := by
    apply Set.Finite.of_finite_image (f := nodeIndex)
    · apply (Set.finite_Iio numNodes).subset
      rintro _ ⟨n, hn, rfl⟩
      exact h1 n hn
    · intro a ha b hb hab
      exact h2 a b ⟨ha, hb, hab⟩
  obtain ⟨L, hL⟩ := Quot.exists_rep hfin.toFinset.val
  refine ⟨L, fun n => ?_⟩
  have hmem : n ∈ hfin.toFinset ↔ inNode n = true := by simp
  rw [← hmem]
  show n ∈ L ↔ n ∈ hfin.toFinset.val
  rw [← hL]
  exact Iff.rfl

theorem crdt_list_sum_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem crdt_list_sum_lt {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x)
    (x0 : α) (hx0 : x0 ∈ L) (hlt : f x0 < g x0) :
    (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => simp at hx0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx0 with rfl | hx
    · have h2 := crdt_list_sum_le l f g (fun x hx => h x (by simp [hx]))
      omega
    · have h1 := h a (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx])) hx
      omega

theorem crdt_list_bound {α : Type} (L : List α) (f : α → Int) : ∃ M : Int, ∀ x ∈ L, f x ≤ M := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (f a) M, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (hM x hx) (le_max_right _ _)

theorem crdt_exists_bound {node : Type} (L1 L2 : List node) (c : node → node → Int) :
    ∃ M : Int, ∀ x y, x ∈ L1 → y ∈ L2 → c x y ≤ M := by
  induction L1 with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨Ma, hMa⟩ := crdt_list_bound L2 (c a)
    refine ⟨max Ma M, fun x y hx hy => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (hMa y hy) (le_max_left _ _)
    · exact le_trans (hM x y hx hy) (le_max_right _ _)

theorem crdt_toNat_sub_le (M a b : Int) (h : a ≤ b) : (M - b).toNat ≤ (M - a).toNat := by
  omega

theorem crdt_toNat_sub_lt (M a b : Int) (h : a < b) (hb : b ≤ M) : (M - b).toNat < (M - a).toNat := by
  omega
end

-- The model declares no safety clause: its obligations are the temporal goals
-- Monotonicity and Convergence. The baseline still needs a complete
-- certificate, so it keeps one cheap, inductive clause.
-- counters start at 0; Increment adds 1 and gossip takes a maximum, so they
-- never become negative.
invariant [counterNonneg] ∀ O V, (0 : Int) ≤ counter O V
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/finitemonotonic-crdt/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

-- lemma module CRDTRank
section
def crdtRank {node : Type} (L : List node) (M : Int) (c : node → node → Int) : Nat :=
  (L.map (fun x => (L.map (fun y => (M - c x y).toNat)).sum)).sum

def crdtBnd {node : Type} (L : List node) (M : Int) (c : node → node → Int) : Prop :=
  ∀ x y, x ∈ L → y ∈ L → c x y ≤ M

def crdtAgree {node : Type} (inN : node → Bool) (c : node → node → Int) : Prop :=
  ∀ n o v, inN n = true → inN o = true → inN v = true → c n v = c o v

theorem crdtRank_lt {node : Type} (L : List node) (M : Int) (c d : node → node → Int)
    (hb : ∀ x y, x ∈ L → y ∈ L → d x y ≤ M)
    (hle : ∀ x y, x ∈ L → y ∈ L → c x y ≤ d x y)
    (x0 y0 : node) (hx0 : x0 ∈ L) (hy0 : y0 ∈ L) (hlt : c x0 y0 < d x0 y0) :
    crdtRank L M d < crdtRank L M c := by
  unfold crdtRank
  refine crdt_list_sum_lt L _ _ ?_ x0 hx0 ?_
  · intro x hx
    exact crdt_list_sum_le L _ _ (fun y hy => crdt_toNat_sub_le M _ _ (hle x y hx hy))
  · exact crdt_list_sum_lt L _ _ (fun y hy => crdt_toNat_sub_le M _ _ (hle x0 y hx0 hy)) y0 hy0
      (crdt_toNat_sub_lt M _ _ hlt (hb x0 y0 hx0 hy0))

theorem crdt_not_agree {node : Type} (inN : node → Bool) (c : node → node → Int)
    (h : ¬ crdtAgree inN c) :
    ∃ a b v, inN a = true ∧ inN b = true ∧ inN v = true ∧ c b v < c a v := by
  unfold crdtAgree at h
  simp only [not_forall] at h
  obtain ⟨n, o, v, hn, ho, hv, hne⟩ := h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨o, n, v, ho, hn, hv, h⟩
  · exact ⟨n, o, v, hn, ho, hv, h⟩

theorem crdt_exists_bnd {node : Type} (L : List node) (c : node → node → Int) :
    ∃ M : Int, crdtBnd L M c :=
  crdt_exists_bound L L c
end

-- lemma module CRDTStep
section
theorem crdt_gossip_progress {node : Type} [DecidableEq node] (inN : node → Bool) (L : List node)
    (hL : ∀ n, n ∈ L ↔ inN n = true) (M : Int) (c cs cs' : node → node → Int) (w w1 : node)
    (hc : ∀ x y, cs x y = c x y) (hb : crdtBnd L M c)
    (hstep : inN w = true ∧ inN w1 = true ∧
      ∀ x y, (if w1 = x then (if inN y = true then (if cs w y > cs w1 y then cs w y else cs w1 y)
        else cs w1 y) else cs x y) = cs' x y) :
    ((∀ x y, cs' x y = c x y) ∧ crdtBnd L M c) ∨
      (∃ d, crdtRank L M d < crdtRank L M c ∧ (∀ x y, cs' x y = d x y) ∧ crdtBnd L M d) := by
  obtain ⟨hw, hw1, hst⟩ := hstep
  have hle : ∀ x y, c x y ≤ cs' x y := by
    intro x y
    have h1 := hst x y
    simp only [hc] at h1
    split_ifs at h1 with h2 h3 h4
    · subst h2; omega
    · subst h2; omega
    · subst h2; omega
    · omega
  have hbnd' : crdtBnd L M cs' := by
    intro x y hx hy
    have h1 := hst x y
    have hbx := hb x y hx hy
    have hbw := hb w y ((hL w).2 hw) hy
    simp only [hc] at h1
    split_ifs at h1 with h2 h3 h4
    · omega
    · subst h2; omega
    · subst h2; omega
    · omega
  by_cases heq : ∀ x y, cs' x y = c x y
  · exact Or.inl ⟨heq, hb⟩
  · right
    simp only [not_forall] at heq
    obtain ⟨x, y, hxy⟩ := heq
    have h1 := hst x y
    simp only [hc] at h1
    have key : w1 = x ∧ inN y = true ∧ c x y < cs' x y := by
      split_ifs at h1 with h2 h3 h4
      · subst h2; exact ⟨rfl, h3, by omega⟩
      · subst h2; exact absurd h1.symm hxy
      · subst h2; exact absurd h1.symm hxy
      · exact absurd h1.symm hxy
    obtain ⟨hx, hy, hlt⟩ := key
    subst hx
    exact ⟨cs', crdtRank_lt L M c cs' hbnd' (fun x y _ _ => hle x y) w1 y ((hL w1).2 hw1)
      ((hL y).2 hy) hlt, fun _ _ => rfl, hbnd'⟩

theorem crdt_gossipmove_progress {node : Type} [DecidableEq node] (inN : node → Bool) (L : List node)
    (hL : ∀ n, n ∈ L ↔ inN n = true) (M : Int) (c cs cs' : node → node → Int) (a b : node)
    (hc : ∀ x y, cs x y = c x y) (hb : crdtBnd L M c)
    (hstep : inN a = true ∧ inN b = true ∧ (∃ v, inN v = true ∧ cs a v > cs b v) ∧
      ∀ x y, (if b = x then (if inN y = true then (if cs a y > cs b y then cs a y else cs b y)
        else cs b y) else cs x y) = cs' x y) :
    ∃ d, crdtRank L M d < crdtRank L M c ∧ (∀ x y, cs' x y = d x y) ∧ crdtBnd L M d := by
  obtain ⟨ha, hb', ⟨v, hv, hlt⟩, hst⟩ := hstep
  rcases crdt_gossip_progress inN L hL M c cs cs' a b hc hb ⟨ha, hb', hst⟩ with h | h
  · exfalso
    have h1 := hst b v
    rw [if_pos rfl, if_pos hv, if_pos hlt] at h1
    have h2 := h.1 b v
    have h3 := hc a v
    have h4 := hc b v
    omega
  · exact h

theorem crdt_cover {node : Type} (L : List node) (cs : node → node → Int) :
    ∃ M : Int, ∃ c : node → node → Int, (∀ x y, cs x y = c x y) ∧ crdtBnd L M c := by
  obtain ⟨M, hM⟩ := crdt_exists_bnd L cs
  exact ⟨M, cs, fun _ _ => rfl, hM⟩
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Monotonicity]
  set_option veil.temporal.moduleAtoms true in
    tintro n o previous
    tclear * - hNext
    tmonotone
    unveil_temporal
    all_goals grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Convergence]
  set_option veil.temporal.moduleAtoms true in
    trintro ⟨hFair, hEv⟩
    tclear hInit hInv
    -- the nodes in `inNode` form a finite list `L` (finiteNodeRange, finiteNodeInjection)
    have hfin : ∃ L : List node, ∀ n, n ∈ L ↔ (readFrom th : Theory node).inNode n = true := by
      have hA := hass
      rw [Assumptions.core_simplified_eq] at hA
      veil_dsimp only [Assumptions.core_simplified] at hA
      exact crdt_finite_nodes _ _ _ hA.1 hA.2
    obtain ⟨L, hL⟩ := hfin
    -- `Agreeing`, stated over the counter
    tsuffices hG : □ ◇ ⌜ crdtAgree (readFrom th : Theory node).inNode counter ⌝ by
      tclear * - hG
      tmonotone
      unveil_temporal
      exact hG _ _ _
    -- move to the suffix where every step is a gossip or a stutter
    tadvance hEv
    trewrite [← Lentil.action_pred_or] at hEv
    -- descent: for a bound `M` on the counters, the rank `crdtRank L M` drops with every
    -- gossip that changes the state, and a disagreement enables some `GossipMove`
    thave hLat : ∀ M : Int, ∀ c : node → node → Int,
        ⌜ counter = c ∧ crdtBnd L M c ⌝ ↝ ⌜ crdtAgree (readFrom th : Theory node).inNode counter ⌝ by
      tintro M
      tclear hNext
      tapply Lentil.leads_to_lattice (show WellFounded (fun d c : node → node → Int => crdtRank L M d < crdtRank L M c) from InvImage.wf _ Nat.lt_wfRel.wf)
      tintro c
      by_cases hag : crdtAgree (readFrom th : Theory node).inNode c
      · tclear * -
        tmonotone
        tintro hc
        tapply Lentil.now_weaken_to_eventually
        tleft
        unveil_temporal
        grind [crdtAgree]
      · obtain ⟨a, b, v, ha, hb, hv, hab⟩ := crdt_not_agree _ _ hag
        tobtain hF := hFair a b
        tclear * - hEv hF
        trevert hEv hF
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · tmonotone
          unveil_temporal
          · rcases crdt_gossip_progress th.inNode L hL M c _ _ _ _ h.1 h.2 h_1 with h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inr h3)
          · grind
        · tmonotone
          unveil_temporal
          all_goals exact Or.inr (crdt_gossipmove_progress th.inNode L hL M c _ _ _ _ h.1 h.2 h_2)
        · tmonotone
          unveil_temporal
          all_goals first | exact ⟨v, hv, by grind⟩ | grind
    -- every state is in some stage
    thave hCover : □ ∃ M : Int, ∃ c : node → node → Int, ⌜ counter = c ∧ crdtBnd L M c ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      exact crdt_cover L _
    tclear * - hLat hCover
    tunfold Lentil.leads_to at hLat
    tsimp only [← Lentil.always_forall] at hLat
    tmonotone
    trcases hCover with ⟨M, c, hF⟩
    tspecialize hLat M c hF
    tassumption

end CRDT
