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
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole
import VeilChain
import ShrinkVCPremises

-- For Support.lean's proofs about the executable `parent` maps: iterates and pigeonhole.

/-! Translation of Leander Jehl's simplified HotStuff, `tla/hotstuff.tla` and `tla/Tree.tla` at
    leandernikolaus/hotstuff-ivy 21ef22e655338d70936807ea8689971e78888402. The quoted source is
    in `reference/`; the mapping and the encoding decisions are in PORTING_NOTES.md. -/

veil module HotStuff

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- Tree.tla: CONSTANT Blocks
type block
-- hotstuff.tla: CONSTANT CNodes, FNodes, Quorums
-- `node` is Nodes == CNodes \cup FNodes; FNodes is observed only through this union.
type node
-- The elements of Quorums, each a set of nodes through its membership.
type quorum
instantiate mem : Membership node quorum
-- [Blocks -> Blocks], the values of `parent`.
type parentMap

-- n \in CNodes
immutable relation CNodes : node → Bool
-- gen == CHOOSE b \in Blocks: TRUE
-- CHOOSE gives one fixed, otherwise unconstrained block.
immutable individual gen : block

-- Functions in [Blocks -> Blocks]: `get m c` is m[c], `set m b p` is [m EXCEPT ![b] = p] and
-- `identity` is [b \in Blocks |-> b].
immutable function get : parentMap → block → block
immutable function set : parentMap → block → block → parentMap
immutable individual identity : parentMap
-- Tree.tla: Ancestor(b, c) == \E i \in Nat: <<b, c>> \in ancestors[i], where ancestors[0] is the
-- identity on Blocks and ancestors[i] = Extend(ancestors[i-1]) adds <<b, c>> when
-- <<b, parent[c]>> is in ancestors[i-1]. It depends on the state only through `parent`:
-- `AncestorOf m b c` is Ancestor(b, c) when parent = m, that is, b = m[m[...m[c]...]] for zero or
-- more applications of m. Its laws are below.
immutable relation AncestorOf : parentMap → block → block → Bool

-- Tree.tla: VARIABLE round, parent
-- Rounds == Nat \cup {-1}; a round is an Int.
function round : block → Int
-- parent \in [Blocks -> Blocks] is a value of the sort `parentMap`, a function from blocks to
-- blocks: `Ancestor` is defined from the whole function, so the function is a value.
individual parent : parentMap
-- hotstuff.tla: VARIABLE votes, lock, max
-- votes[b] \in SUBSET Nodes: `votes b n` is n \in votes[b].
relation votes : block → node → Bool
function lock : node → block
function max : node → Int

#gen_state

-- ASSUME QuorumAssumption ==
--             /\ \A Q \in Quorums : Q \subseteq Nodes
--             /\ \A Q1, Q2 \in Quorums : \E n \in CNodes: n \in (Q1 \cap Q2)
--             /\ \A Q \in Quorums: \A S \in SUBSET Nodes:
--                                 Q \subseteq S => S \in Quorums
--             /\ Nodes \in Quorums
-- The first conjunct is a sort fact. The third, upward closure, is used in `Confirmed`: with it,
-- votes[b] \in Quorums holds exactly when some quorum is a subset of votes[b].
assumption [QuorumIntersection] ∀ (Q1 Q2 : quorum), ∃ n, CNodes n ∧ n ∈ Q1 ∧ n ∈ Q2
assumption [NodesQuorum] ∃ (Q : quorum), ∀ (n : node), n ∈ Q
-- ASSUME ExistsBlock == Blocks /= {} is a sort fact (`gen` is a block).

-- Functions in [Blocks -> Blocks]: EXCEPT and the identity.
assumption [get_set_same] ∀ (m : parentMap) (b p : block), get (set m b p) b = p
assumption [get_set_other] ∀ (m : parentMap) (b p c : block), c ≠ b → get (set m b p) c = get m c
assumption [get_identity] ∀ (b : block), get identity b = b

-- Ancestor as Tree.tla defines it, the reflexive-transitive closure of a function: laws that hold
-- for every function m on a finite set (PORTING_NOTES.md; proved for the executable maps in
-- Support.lean). The closure is not first-order definable from m, so these are the laws that the
-- solver sees in place of the definition.
-- ancestors[i] = Extend(ancestors[i-1]): b is an ancestor of c iff b = c or b is an ancestor
-- of m[c].
assumption [Ancestor_unfold] ∀ (m : parentMap) (b c : block),
  AncestorOf m b c ↔ b = c ∨ AncestorOf m b (get m c)
-- A block that is its own parent has itself as its only ancestor.
assumption [Ancestor_root] ∀ (m : parentMap) (b c : block),
  get m c = c → (AncestorOf m b c ↔ b = c)
assumption [Ancestor_trans] ∀ (m : parentMap) (a b c : block),
  AncestorOf m a b → AncestorOf m b c → AncestorOf m a c
-- [m EXCEPT ![b] = p] leaves the ancestors of c unchanged when b is not one of them.
assumption [Ancestor_set_other] ∀ (m : parentMap) (b p x c : block),
  ¬ AncestorOf m b c → (AncestorOf (set m b p) x c ↔ AncestorOf m x c)
-- If b is its own parent in m, the ancestors of c in [m EXCEPT ![b] = p] are its ancestors in m,
-- and, when b is one of them, the ancestors of p in [m EXCEPT ![b] = p].
assumption [Ancestor_set_root] ∀ (m : parentMap) (b p x c : block),
  get m b = b → (AncestorOf (set m b p) x c ↔
    AncestorOf m x c ∨ (AncestorOf m b c ∧ AncestorOf (set m b p) x p))

-- Ancestor(b, c), evaluated in the current state.
ghost relation Ancestor (b c : block) := AncestorOf parent b c

-- Proposed(b) == /\ b \in Blocks
--                /\ round[b] /= -1
ghost relation Proposed (b : block) := round b ≠ -1

-- Confirmed(b) == /\ Proposed(b)
--                 /\ votes[b] \in Quorums
-- votes[b] \subseteq Nodes, so by upward closure votes[b] \in Quorums holds exactly when
-- some Q \in Quorums is a subset of votes[b].
ghost relation Confirmed (b : block) := Proposed b ∧ ∃ (Q : quorum), ∀ n, n ∈ Q → votes b n

-- Init == /\ lock = [n \in Nodes |-> gen]
--         /\ max = [n \in Nodes |-> 0]
--         /\ round = [[b \in Blocks |-> -1] EXCEPT ![gen]=0]
--         /\ parent = [b \in Blocks |-> b]
--         /\ votes = [[b \in Blocks |-> {}] EXCEPT ![gen]=Nodes]
after_init {
  lock N := gen
  max N := (0 : Int)
  round B := if B = gen then (0 : Int) else (-1 : Int)
  parent := identity
  votes B N := if B = gen then true else false
}

-- propose(b,p,r) == /\ round' = [round EXCEPT ![b] = r]
--                   /\ parent' = [parent EXCEPT ![b] = p]
--
-- Propose(b,p,r) == /\ b \in Blocks
--                   /\ ~ Proposed(b)
--                   /\ Confirmed(p)
--                   /\ r > round[p]
--                   /\ propose(b,p,r)
--                   /\ UNCHANGED <<lock, max, votes>>
-- `\E r \in Rounds` of Next is a choice in the action, `r \in Rounds` written out.
action Propose (b p : block) {
  require ¬ Proposed b
  require Confirmed p
  let r : Int :| (r ≥ 0 ∨ r = -1) ∧ r > round p
  round b := r
  parent := set parent b p
}

-- vote(n,b) == /\ max' = [max EXCEPT ![n] = round[b]]
--              /\ votes' = [votes EXCEPT ![b] = votes[b]\cup {n}]
--              /\ IF round[parent[parent[b]]] > round[lock[n]]
--                     THEN lock' = [lock EXCEPT ![n] = parent[parent[b]]]
--                 ELSE lock' = lock
--
-- Vote(n,b) == /\ Proposed(b)
--              /\ n \in Nodes
--              /\ \/ n \notin CNodes
--                 \/ /\ round[b] > max[n]
--                    /\ round[lock[n]] <= round[parent[b]]
--              /\ vote(n,b)
--              /\ UNCHANGED <<round, parent>>
-- Every read is of the old state: `lock n` is read before it is written.
action Vote (n : node) (b : block) {
  require Proposed b
  require ¬ CNodes n ∨ (round b > max n ∧ round (lock n) ≤ round (get parent b))
  if round (get parent (get parent b)) > round (lock n) then
    lock n := get parent (get parent b)
  max n := round b
  votes b n := true
}

-- Next == \/ \E b,p \in Blocks: \E r \in Rounds: Propose(b,p,r)
--         \/ \E b \in Blocks: \E n \in Nodes: Vote(n,b)

-- chain(b,c) == /\ parent[parent[c]] = b
--               /\ round[c] <= round[parent[c]] + 1
--               /\ round[parent[c]] <= round[b] + 1
ghost relation chain (b c : block) :=
  get parent (get parent c) = b ∧ round c ≤ round (get parent c) + 1 ∧
    round (get parent c) ≤ round b + 1

-- Committed(b) == \E c \in Blocks:
--                /\ chain(b,c)
--                /\ Confirmed(c)
ghost relation Committed (b : block) := ∃ c, chain b c ∧ Confirmed c

-- cc(b,c) == /\ Committed(b)
--            /\ Confirmed(c)
--            /\ round[b] <= round[c]
ghost relation cc (b c : block) := Committed b ∧ Confirmed c ∧ round b ≤ round c

-- Correct ==  \A b, c \in Blocks:
--                cc(b,c)
--                => Ancestor(b,c)
safety [Correct] ∀ (b c : block), cc b c → Ancestor b c

-- Safe == \A b,c \in Blocks: Committed(b) /\ Committed(c)
--                         => Ancestor(c,b) \/ Ancestor(b,c)
safety [Safe] ∀ (b c : block), Committed b ∧ Committed c → Ancestor c b ∨ Ancestor b c

-- lemma module correct_core_mod
section
theorem correct_core {α : Type} (p : α → α) (rnd : α → Int) (gen : α) (Conf : α → Prop)
    (Anc : α → α → Prop)
    (anc_unf : ∀ b c, Anc b c ↔ b = c ∨ Anc b (p c))
    (anc_tr : ∀ a b c, Anc a b → Anc b c → Anc a c)
    (conf_prop : ∀ B, Conf B → rnd B ≠ -1)
    (conf_unique : ∀ B1 B2, Conf B1 → Conf B2 → rnd B1 = rnd B2 → B1 = B2)
    (conf_order : ∀ B1 B2, Conf B1 → Conf B2 → rnd B1 < rnd B2 → rnd (p (p B1)) ≤ rnd (p B2))
    (crossing : ∀ C R, rnd C ≠ -1 → 0 ≤ R → R < rnd C → ∃ A, Anc A C ∧ R < rnd A ∧ rnd (p A) ≤ R)
    (parent_conf : ∀ B, rnd B ≠ -1 → Conf (p B))
    (parent_round : ∀ B, rnd B ≠ -1 → B ≠ gen → rnd (p B) < rnd B)
    (anc_conf : ∀ A C, Anc A C → Conf C → Conf A)
    (gen_root : p gen = gen)
    (round_range : ∀ B, -1 ≤ rnd B) :
    ∀ x d c, p (p d) = x → rnd d ≤ rnd (p d) + 1 → rnd (p d) ≤ rnd x + 1 → Conf d → Conf c →
      rnd x ≤ rnd c → Anc x c := by
  intro x d c hgp h1 h2 hd hc hxc
  have hd1 : Conf (p d) := parent_conf d (conf_prop d hd)
  have hx : Conf x := hgp ▸ parent_conf (p d) (conf_prop _ hd1)
  have hxx : Anc x x := (anc_unf x x).mpr (Or.inl rfl)
  have hxd1 : Anc x (p d) := (anc_unf x (p d)).mpr (Or.inr (by rw [hgp]; exact hxx))
  have hxd : Anc x d := (anc_unf x d).mpr (Or.inr hxd1)
  have sub : ∀ y, Conf y → rnd x ≤ rnd y → rnd y ≤ rnd d → Anc x y := by
    intro y hy hy1 hy2
    have key : rnd y = rnd x ∨ rnd y = rnd (p d) ∨ rnd y = rnd d := by
      by_cases hdg : d = gen
      · have hpd : p d = gen := by rw [hdg]; exact gen_root
        have hxg : x = gen := by rw [← hgp, hpd]; exact gen_root
        have : rnd x = rnd d := by rw [hxg, hdg]
        left; omega
      · have A1 := parent_round d (conf_prop d hd) hdg
        by_cases hpg : p d = gen
        · have hxg : x = gen := by rw [← hgp, hpg]; exact gen_root
          have : rnd x = rnd (p d) := by rw [hxg, hpg]
          omega
        · have A2 := parent_round (p d) (conf_prop _ hd1) hpg
          rw [hgp] at A2
          omega
    rcases key with k | k | k
    · rw [conf_unique y x hy hx k]; exact hxx
    · rw [conf_unique y (p d) hy hd1 k]; exact hxd1
    · rw [conf_unique y d hy hd k]; exact hxd
  by_cases hle : rnd c ≤ rnd d
  · exact sub c hc hxc hle
  · have hlt : rnd d < rnd c := by omega
    have hd0 : 0 ≤ rnd d := by
      have := round_range d
      have := conf_prop d hd
      omega
    obtain ⟨A, hAc, hRA, hpA⟩ := crossing c (rnd d) (conf_prop c hc) hd0 hlt
    have hA : Conf A := anc_conf A c hAc hc
    have ho := conf_order d A hd hA hRA
    rw [hgp] at ho
    have hpAc : Conf (p A) := parent_conf A (conf_prop A hA)
    have hxpA : Anc x (p A) := sub (p A) hpAc ho hpA
    have hxA : Anc x A := (anc_unf x A).mpr (Or.inr hxpA)
    exact anc_tr x A c hxA hAc
end

-- The build's draft invariant
-- Draft invariant for HotStuff (v0).
-- Plan: local inductive clauses; Correct and Safe derived in one state.

-- Representation of the block tree.
invariant [round_range] ∀ (B : block), (-1 : Int) ≤ round B
invariant [gen_round] round gen = (0 : Int)
invariant [gen_root] get parent gen = gen
invariant [unproposed_root] ∀ (B : block), round B = (-1 : Int) → get parent B = B
invariant [votes_proposed] ∀ (B : block) (N : node), votes B N → round B ≠ (-1 : Int)
invariant [parent_round] ∀ (B : block), round B ≠ (-1 : Int) → B ≠ gen → round (get parent B) < round B
invariant [parent_confirmed] ∀ (B : block), round B ≠ (-1 : Int) → Confirmed (get parent B)
invariant [lock_proposed] ∀ (N : node), round (lock N) ≠ (-1 : Int)

-- Voting discipline of correct nodes.
invariant [vote_max] ∀ (N : node) (B : block), CNodes N → votes B N → round B ≤ max N
invariant [vote_unique] ∀ (N : node) (B1 B2 : block), CNodes N → votes B1 N → votes B2 N →
  round B1 = round B2 → B1 = B2
invariant [lock_gp] ∀ (N : node) (B : block), CNodes N → votes B N →
  round (get parent (get parent B)) ≤ round (lock N)
invariant [vote_order] ∀ (N : node) (B1 B2 : block), CNodes N → votes B1 N → votes B2 N →
  round B1 < round B2 → round (get parent (get parent B1)) ≤ round (get parent B2)

-- Ancestors.
invariant [anc_proposed] ∀ (A C : block), Ancestor A C → round C ≠ (-1 : Int) → round A ≠ (-1 : Int)
invariant [anc_confirmed] ∀ (A C : block), Ancestor A C → Confirmed C → Confirmed A
-- Every proposed block whose round exceeds R ≥ 0 has an ancestor crossing R
-- (replaces induction over rounds in the safety argument).
invariant [crossing] ∀ (C : block) (R : Int), round C ≠ (-1 : Int) → (0 : Int) ≤ R → R < round C →
  ∃ A, Ancestor A C ∧ R < round A ∧ round (get parent A) ≤ R

-- Quorum consequences (single state).
invariant [conf_unique] ∀ (B1 B2 : block), Confirmed B1 → Confirmed B2 → round B1 = round B2 → B1 = B2
derive [conf_unique] from [vote_unique]
invariant [conf_order] ∀ (B1 B2 : block), Confirmed B1 → Confirmed B2 → round B1 < round B2 →
  round (get parent (get parent B1)) ≤ round (get parent B2)
derive [conf_order] from [vote_order]

-- The target's safety, in one state.
derive [Correct] from [conf_unique, conf_order, crossing, parent_confirmed, parent_round, anc_confirmed, gen_root, round_range]
derive [Safe] from [Correct, parent_confirmed]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Safe_derived (ρ : Type) (σ : Type) (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] [mem : Membership node quorum] (parentMap : Type)
    [parentMap_dec_eq : DecidableEq.{1} parentMap] [parentMap_inhabited : Inhabited.{1} parentMap]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory block node quorum parentMap) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited ρ_sub th) →
        (@Correct ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
            quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@parent_confirmed ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
              quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
              st) →
            (@Safe ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
              quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
              st) := by
  unveil_named [Correct, parent_confirmed]
  intro d1 h1a h1b h1c h1d Q1 hQ1 d2 h2a h2b h2c h2d Q2 hQ2
  have p1 := h_parent_confirmed d1 h1d
  have p1' := h_parent_confirmed _ p1.1
  have p2 := h_parent_confirmed d2 h2d
  have p2' := h_parent_confirmed _ p2.1
  rw [h1a] at p1'
  rw [h2a] at p2'
  obtain ⟨nb, Qb, hQb⟩ := p1'
  obtain ⟨nc, Qc, hQc⟩ := p2'
  rcases le_total (st.round b) (st.round c) with h | h
  · right
    exact h_Correct b c d1 h1a h1b h1c h1d Q1 hQ1 nc Qc hQc h
  · left
    exact h_Correct c b d2 h2a h2b h2c h2d Q2 hQ2 nb Qb hQb h

@[veil]
theorem Correct_derived (ρ : Type) (σ : Type) (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] [mem : Membership node quorum] (parentMap : Type)
    [parentMap_dec_eq : DecidableEq.{1} parentMap] [parentMap_inhabited : Inhabited.{1} parentMap]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory block node quorum parentMap) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited ρ_sub th) →
        (@conf_unique ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
            quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@conf_order ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
              quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
              st) →
            (@crossing ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
                quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@parent_confirmed ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                  quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful
                  σ_sub ρ_sub th st) →
                (@parent_round ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                    quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@anc_confirmed ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                      quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@gen_root ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                        quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@round_range ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                          quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@Correct ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum
                          quorum_dec_eq quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨-, -, -, -, -, hu, -, ht, -, -⟩ := has
  intro d h1 h2 h3 h4 q hq h5 q' hq' h6
  exact correct_core (th.get st.parent) st.round th.gen
    (fun y => ¬ st.round y = -1 ∧ ∃ Q, ∀ n ∈ Q, st.votes y n = true)
    (fun a b => th.AncestorOf st.parent a b = true)
    (fun b c => hu st.parent b c)
    (fun a b c => ht st.parent a b c)
    (fun B hB => hB.1)
    (fun B1 B2 h1 h2 hr => h_conf_unique B1 B2 h1.1 h1.2.choose h1.2.choose_spec h2.1 h2.2.choose h2.2.choose_spec hr)
    (fun B1 B2 h1 h2 hr => h_conf_order B1 B2 h1.1 h1.2.choose h1.2.choose_spec h2.1 h2.2.choose h2.2.choose_spec hr)
    h_crossing
    (fun B hB => h_parent_confirmed B hB)
    h_parent_round
    (fun A C hA hC => h_anc_confirmed A C hA hC.1 hC.2.choose hC.2.choose_spec)
    h_gen_root
    h_round_range
    b d c h1 h2 h3 ⟨h4, q, hq⟩ ⟨h5, q', hq'⟩ h6

@[veil]
theorem Propose_crossing (ρ : Type) (σ : Type) (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] [mem : Membership node quorum] (parentMap : Type)
    [parentMap_dec_eq : DecidableEq.{1} parentMap] [parentMap_inhabited : Inhabited.{1} parentMap]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain block node quorum parentMap __veil_f)
          (State.Label.toCodomain block node quorum parentMap __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory block node quorum parentMap) ρ]
    [Propose_dec_0 :
      veil_delta% @HotStuff.Propose._veil_dec_type_0 block χ node quorum parentMap χ_rep mem] :
    ∀ (b : block) (p : block),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Propose.ext ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub
          Propose_dec_0 b p)
        (@Assumptions ρ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited ρ_sub)
        (@Invariants ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@crossing ρ σ block block_dec_eq block_inhabited node node_dec_eq node_inhabited quorum quorum_dec_eq
          quorum_inhabited mem parentMap parentMap_dec_eq parentMap_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [crossing, anc_proposed, parent_confirmed]
  obtain ⟨_, _, hgs, hgo, _, hunf, _, _, hso, _⟩ := has
  intro hb hp Q _ r _ hr C R hC hR0 hR
  have hnb : ∀ C, ¬ st.round C = -1 → th.AncestorOf st.parent b C = false := by
    intro C hC
    cases h' : th.AncestorOf st.parent b C
    · rfl
    · exact absurd hb (h_anc_proposed b C h' hC)
  have hne : ∀ A C, th.AncestorOf st.parent A C = true → ¬ st.round C = -1 → ¬ b = A := by
    intro A C h hC hbA
    exact h_anc_proposed A C h hC (hbA ▸ hb)
  have hnb' : ∀ B, ¬ st.round B = -1 → ¬ b = th.get st.parent B := by
    intro B hB hbB
    exact (h_parent_confirmed B hB).1 (hbB ▸ hb)
  by_cases hbC : b = C
  · subst hbC
    rw [if_pos rfl] at hR
    have hpb : ¬ b = p := fun h => hp (by rw [← h]; exact hb)
    by_cases hpR : st.round p ≤ R
    · refine ⟨b, ?_, ?_, ?_⟩
      · rw [hunf]; left; rfl
      · rw [if_pos rfl]; exact hR
      · rw [hgs, if_neg hpb]; exact hpR
    · have hpR' : R < st.round p := not_le.mp hpR
      obtain ⟨A, hA, hRA, hpA⟩ := h_crossing p R hp hR0 hpR'
      have hAb := hne A p hA hp
      refine ⟨A, ?_, ?_, ?_⟩
      · rw [hunf, hgs]; right
        rw [hso _ _ _ _ _ (hnb p hp)]; exact hA
      · rw [if_neg hAb]; exact hRA
      · rw [hgo _ _ _ _ (Ne.symm hAb)]
        rw [if_neg (hnb' A (h_anc_proposed A p hA hp))]; exact hpA
  · rw [if_neg hbC] at hC hR
    obtain ⟨A, hA, hRA, hpA⟩ := h_crossing C R hC hR0 hR
    have hAb := hne A C hA hC
    refine ⟨A, ?_, ?_, ?_⟩
    · rw [hso _ _ _ _ _ (hnb C hC)]; exact hA
    · rw [if_neg hAb]; exact hRA
    · rw [hgo _ _ _ _ (Ne.symm hAb)]
      rw [if_neg (hnb' A (h_anc_proposed A C hA hC))]; exact hpA
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/hotstuff/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end HotStuff
